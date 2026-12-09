import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.Powerset

/-!
Mukherjee and Ray, arXiv:2611.10985v1, §5, Problem 5.2, first sentence.
The cycle-and-tree formula follows the definitions at TrureTuring commit
837f9c718ae0607cf45876459311ba4677717d22.
-/

open SimpleGraph Polynomial
open Relation (ReflTransGen)
open scoped BigOperators Fin.NatCast

/-- The closure `cl(S)` under the color change rule: a black vertex all of whose neighbours except `w`
    are black forces `w` black. `Black G S` is the least vertex set containing `S` and closed under the rule. -/
inductive MukherjeeRayUnicyclic.Black {V : Type*} (G : SimpleGraph V) (S : Set V) : V → Prop
  | seed {v : V} : v ∈ S → MukherjeeRayUnicyclic.Black G S v
  | force {u w : V} : MukherjeeRayUnicyclic.Black G S u → G.Adj u w →
      (∀ x : V, G.Adj u x → x ≠ w → MukherjeeRayUnicyclic.Black G S x) → MukherjeeRayUnicyclic.Black G S w

/-- `S` is a zero forcing set when `cl(S) = V`. -/
def MukherjeeRayUnicyclic.IsZeroForcing {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop := ∀ v : V, MukherjeeRayUnicyclic.Black G S v

/-- Connectivity is required only of the initially induced subgraph. -/
def MukherjeeRayUnicyclic.connectedForcing {V : Type*} (G : SimpleGraph V) (S : Finset V) : Prop :=
  (G.induce (S : Set V)).Connected ∧ MukherjeeRayUnicyclic.IsZeroForcing G (S : Set V)

/-- The number of actual cardinality-i connected zero forcing subsets. -/
noncomputable def MukherjeeRayUnicyclic.coefficient {V : Type*} [Fintype V] (G : SimpleGraph V) (i : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun S : Finset V => S.card = i ∧ MukherjeeRayUnicyclic.connectedForcing G S).card

variable {V : Type*} {G : SimpleGraph V} {a : V} {c : G.Walk a a}
variable {hG : G.Connected} {m : ℕ}

/-- All simple closed walks traverse the same undirected edges as the given cycle. -/
def MukherjeeRayUnicyclic.UniqueCycle (c : G.Walk a a) : Prop :=
  c.IsCycle ∧ ∀ (v : V) (q : G.Walk v v), q.IsCycle → q.edgeSet = c.edgeSet

/-- The graph after deleting precisely the edges traversed by the cycle. -/
def MukherjeeRayUnicyclic.residual (c : G.Walk a a) : SimpleGraph V := G.deleteEdges c.edgeSet

theorem MukherjeeRayUnicyclic.residual_adj_or_cycle_edge {c : G.Walk a a} {v w : V} :
    G.Adj v w ↔ (MukherjeeRayUnicyclic.residual c).Adj v w ∨ s(v, w) ∈ c.edgeSet := by
  classical
  rw [MukherjeeRayUnicyclic.residual, deleteEdges_adj]
  constructor
  · intro h
    by_cases he : s(v, w) ∈ c.edgeSet
    · exact Or.inr he
    · exact Or.inl ⟨h, he⟩
  · rintro (⟨h, _⟩ | h)
    · exact h
    · exact c.adj_of_mem_edges h

private theorem MukherjeeRayUnicyclic.reach_cycle_from_walk {c : G.Walk a a} {v w : V}
    (p : G.Walk v w) (hw : w ∈ c.support) :
    ∃ r ∈ c.support, (MukherjeeRayUnicyclic.residual c).Reachable v r := by
  induction p with
  | nil => exact ⟨_, hw, Reachable.refl _⟩
  | cons h p ih =>
    rcases MukherjeeRayUnicyclic.residual_adj_or_cycle_edge.mp h with hr | he
    · obtain ⟨r, hm, hp⟩ := ih hw
      exact ⟨r, hm, hr.reachable.trans hp⟩
    · exact ⟨_, c.fst_mem_support_of_mem_edges he, Reachable.refl _⟩

private theorem MukherjeeRayUnicyclic.residual_reaches_root {c : G.Walk a a} (hG : G.Connected) (v : V) :
    ∃ r ∈ c.support, (MukherjeeRayUnicyclic.residual c).Reachable v r := by
  obtain ⟨p⟩ := hG v a
  exact MukherjeeRayUnicyclic.reach_cycle_from_walk p c.end_mem_support

/-- The native root of a vertex, found in the actual edge-deleted graph. -/
noncomputable def MukherjeeRayUnicyclic.root (c : G.Walk a a) (hG : G.Connected) (v : V) : V :=
  (MukherjeeRayUnicyclic.residual_reaches_root (c := c) hG v).choose

/-- A vertex's distance from its own native residual root. -/
noncomputable def MukherjeeRayUnicyclic.depth (c : G.Walk a a) (hG : G.Connected) (v : V) : ℕ :=
  (MukherjeeRayUnicyclic.residual c).dist (MukherjeeRayUnicyclic.root c hG v) v

/-- Point each residual edge away from the root of its component. -/
def MukherjeeRayUnicyclic.Child (c : G.Walk a a) (hG : G.Connected) (u v : V) : Prop :=
  (MukherjeeRayUnicyclic.residual c).Adj u v ∧ MukherjeeRayUnicyclic.depth c hG v = MukherjeeRayUnicyclic.depth c hG u + 1

def MukherjeeRayUnicyclic.Descendant (c : G.Walk a a) (hG : G.Connected) : V → V → Prop :=
  ReflTransGen (MukherjeeRayUnicyclic.Child c hG)

/-- Every vertex below w has at most one child. In particular a leaf satisfies this condition. -/
private def MukherjeeRayUnicyclic.UnaryBelow (c : G.Walk a a) (hG : G.Connected) (w : V) : Prop :=
  ∀ ⦃u x y : V⦄, MukherjeeRayUnicyclic.Descendant c hG w u → MukherjeeRayUnicyclic.Child c hG u x → MukherjeeRayUnicyclic.Child c hG u y → x = y

/-- The indicated cyclic ordering is read directly from the native cycle walk. -/
def MukherjeeRayUnicyclic.cycleVertex (c : G.Walk a a) (i : Fin (m + 3)) : V := c.getVert i.val

private def MukherjeeRayUnicyclic.gapIndex (b : Fin (m + 3)) (j : ℕ) : Fin (m + 3) := b + (j : Fin (m + 3))

private def MukherjeeRayUnicyclic.gapVertex (c : G.Walk a a) (b : Fin (m + 3)) (j : ℕ) : V :=
  MukherjeeRayUnicyclic.cycleVertex c (MukherjeeRayUnicyclic.gapIndex b j)

/-- The arc of the vertices `a, a + 1, …, a + (i - 1)` of the cycle on `Fin (m + 3)`. -/
def MukherjeeRayUnicyclic.arc (a : Fin (m + 3)) (i : ℕ) : Finset (Fin (m + 3)) :=
  Finset.univ.filter fun x => (x - a).val < i

private noncomputable instance MukherjeeRayUnicyclic.childFintype [Fintype V] (w : V) :
    Fintype {v : V // MukherjeeRayUnicyclic.Child c hG w v} := Fintype.ofFinite _

private noncomputable def MukherjeeRayUnicyclic.pathChildren [Fintype V] (w : V) : Finset {v : V // MukherjeeRayUnicyclic.Child c hG w v} := by
  classical
  exact Finset.univ.filter (fun i => MukherjeeRayUnicyclic.UnaryBelow c hG i.val)

variable [Fintype V] [DecidableEq V]

/-- The two bottom-up rules applied to a family of child polynomials. -/
private noncomputable def MukherjeeRayUnicyclic.rootStep (c : G.Walk a a) (hG : G.Connected) (P : V → ℕ[X]) (w : V) :
    Bool → ℕ[X]
  | false => X * ∏ i : {v : V // MukherjeeRayUnicyclic.Child c hG w v}, P i.val
  | true => X * ∑ i ∈ MukherjeeRayUnicyclic.pathChildren (c := c) (hG := hG) w,
      ∏ j ∈ (Finset.univ.erase i : Finset {v : V // MukherjeeRayUnicyclic.Child c hG w v}), P j.val

private noncomputable def MukherjeeRayUnicyclic.remainingDepth (c : G.Walk a a) (hG : G.Connected) (w : V) : ℕ :=
  Finset.univ.sup (MukherjeeRayUnicyclic.depth c hG) - MukherjeeRayUnicyclic.depth c hG w

private noncomputable def MukherjeeRayUnicyclic.rootRounds (c : G.Walk a a) (hG : G.Connected) :
    ℕ → V → ℕ[X]
  | 0 => fun _ => 0
  | n+1 => fun w =>
    MukherjeeRayUnicyclic.rootStep c hG (MukherjeeRayUnicyclic.rootRounds c hG n) w false + MukherjeeRayUnicyclic.rootStep c hG (MukherjeeRayUnicyclic.rootRounds c hG n) w true

/-- The bottom-up value at a vertex, after sufficiently many child-first evaluations. -/
noncomputable def MukherjeeRayUnicyclic.computedRoot (c : G.Walk a a) (hG : G.Connected) (w : V) : ℕ[X] :=
  MukherjeeRayUnicyclic.rootRounds c hG (MukherjeeRayUnicyclic.remainingDepth c hG w + 1) w

noncomputable def MukherjeeRayUnicyclic.computedRootState (c : G.Walk a a) (hG : G.Connected) (w : V)
    (flag : Bool) : ℕ[X] :=
  MukherjeeRayUnicyclic.rootStep c hG (MukherjeeRayUnicyclic.computedRoot c hG) w flag

/-- Omitted roots must each have a single path below them, possibly a single vertex. -/
private def MukherjeeRayUnicyclic.OmittedPaths (c : G.Walk a a) (hG : G.Connected) (A : Finset (Fin (m + 3))) : Prop :=
  ∀ i ∉ A, MukherjeeRayUnicyclic.UnaryBelow c hG (MukherjeeRayUnicyclic.cycleVertex c i)

/-- A proper cycle arc has a start and a length between two and the cycle length minus one. -/
private def MukherjeeRayUnicyclic.ProperArc (m : ℕ) := {p : Fin (m + 3) × Fin (m + 3) // 2 ≤ p.2.val}

private noncomputable instance MukherjeeRayUnicyclic.properArcFintype (m : ℕ) : Fintype (MukherjeeRayUnicyclic.ProperArc m) := by
  unfold MukherjeeRayUnicyclic.ProperArc
  exact Fintype.ofFinite _

private def MukherjeeRayUnicyclic.ProperArc.start (p : MukherjeeRayUnicyclic.ProperArc m) : Fin (m + 3) := p.val.1
private def MukherjeeRayUnicyclic.ProperArc.length (p : MukherjeeRayUnicyclic.ProperArc m) : ℕ := p.val.2.val
private def MukherjeeRayUnicyclic.ProperArc.vertices (p : MukherjeeRayUnicyclic.ProperArc m) : Finset (Fin (m + 3)) := MukherjeeRayUnicyclic.arc p.start p.length
private def MukherjeeRayUnicyclic.ProperArc.gapSize (p : MukherjeeRayUnicyclic.ProperArc m) : ℕ := m + 3 - p.length
private def MukherjeeRayUnicyclic.ProperArc.gapBase (p : MukherjeeRayUnicyclic.ProperArc m) : Fin (m + 3) := MukherjeeRayUnicyclic.gapIndex p.start (p.length - 1)
private def MukherjeeRayUnicyclic.ProperArc.left (p : MukherjeeRayUnicyclic.ProperArc m) : Fin (m + 3) := MukherjeeRayUnicyclic.gapIndex p.gapBase 0
private def MukherjeeRayUnicyclic.ProperArc.right (p : MukherjeeRayUnicyclic.ProperArc m) : Fin (m + 3) := MukherjeeRayUnicyclic.gapIndex p.gapBase (p.gapSize + 1)

private def MukherjeeRayUnicyclic.ProperArc.state (p : MukherjeeRayUnicyclic.ProperArc m) (f : Bool × Bool) (i : Fin (m + 3)) : Option Bool :=
  if i = p.left then some f.1 else if i = p.right then some f.2 else none

/-- A block inside the gap means the omitted root has a child. At the two
selected endpoints it means the corresponding state is one. -/
private def MukherjeeRayUnicyclic.flaggedBlock (c : G.Walk a a) (hG : G.Connected)
    (p : MukherjeeRayUnicyclic.ProperArc m) (flags : Bool × Bool) (i : ℕ) : Prop :=
  if i = 0 then flags.1 = true
  else if i = p.gapSize + 1 then flags.2 = true
  else ∃ w, MukherjeeRayUnicyclic.Child c hG (MukherjeeRayUnicyclic.gapVertex c p.gapBase i) w

private def MukherjeeRayUnicyclic.GapTest (c : G.Walk a a) (hG : G.Connected)
    (p : MukherjeeRayUnicyclic.ProperArc m) (flags : Bool × Bool) : Prop :=
  ∀ ⦃i j : ℕ⦄, j ≤ p.gapSize + 1 → i + 2 ≤ j →
    MukherjeeRayUnicyclic.flaggedBlock c hG p flags i → ¬ MukherjeeRayUnicyclic.flaggedBlock c hG p flags j

/-- Contribution of an arc with the two prescribed endpoint states. -/
private noncomputable def MukherjeeRayUnicyclic.arcContribution (c : G.Walk a a) (hG : G.Connected)
    (p : MukherjeeRayUnicyclic.ProperArc m) (f : Bool × Bool) : ℕ[X] := by
  classical
  exact if MukherjeeRayUnicyclic.OmittedPaths c hG p.vertices ∧ MukherjeeRayUnicyclic.GapTest c hG p f then
    ∏ i : Fin (m+3), if i ∈ p.vertices then
      match p.state f i with
      | none => MukherjeeRayUnicyclic.computedRoot c hG (MukherjeeRayUnicyclic.cycleVertex c i)
      | some b => MukherjeeRayUnicyclic.computedRootState c hG (MukherjeeRayUnicyclic.cycleVertex c i) b
    else 1
  else 0

/-- The full-cycle term plus the sum over proper arcs with admissible endpoint flags. -/
private noncomputable def MukherjeeRayUnicyclic.indexedPolynomial (c : G.Walk a a) (hG : G.Connected) (m : ℕ) : ℕ[X] :=
  (∏ i : Fin (m + 3), MukherjeeRayUnicyclic.computedRoot c hG (MukherjeeRayUnicyclic.cycleVertex c i)) +
    ∑ p : MukherjeeRayUnicyclic.ProperArc m, ∑ f : Bool × Bool, MukherjeeRayUnicyclic.arcContribution c hG p f

/-- The connected zero forcing polynomial from the native cycle and the two rooted states. -/
noncomputable def MukherjeeRayUnicyclic.unicyclicPolynomial (c : G.Walk a a) (hG : G.Connected) : ℕ[X] :=
  MukherjeeRayUnicyclic.indexedPolynomial c hG (c.length - 3)

/-- The cycle-and-tree formula gives the connected zero forcing count at every degree. -/
def wishpool_target_prop : Prop :=
  ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : G.Connected) (a : V) (c : G.Walk a a),
    MukherjeeRayUnicyclic.UniqueCycle c →
    ∀ k : ℕ, (MukherjeeRayUnicyclic.unicyclicPolynomial c hG).coeff k =
      MukherjeeRayUnicyclic.coefficient G k
