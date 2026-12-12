-- trureturing-ref: 837f9c718ae0607cf45876459311ba4677717d22
import Target
import D5.S3.Combinatorics.Graph.ZeroForcing.Unicyclic.Polynomial

open D5.S3.Combinatorics.GeneralizedPetersen.ZeroForcingThree in
private theorem black_iff_upstream {V : Type*} {G : SimpleGraph V} {S : Set V} {v : V} :
    MukherjeeRayUnicyclic.Black G S v ↔ Black G S v := by
  constructor
  · intro h
    induction h with
    | seed hv => exact Black.init hv
    | force _ hAdj _ ihSource ihNeighbors =>
      exact Black.force ihSource hAdj (fun x hux hxw => ihNeighbors x hux hxw)
  · intro h
    induction h with
    | init hv => exact MukherjeeRayUnicyclic.Black.seed hv
    | force _ hAdj _ ihSource ihNeighbors =>
      exact MukherjeeRayUnicyclic.Black.force ihSource hAdj
        (fun x hux hxw => ihNeighbors x hux hxw)

open D5.S3.Combinatorics.GeneralizedPetersen.ZeroForcingThree in
open D5.S3.Combinatorics.Graph.ZeroForcing in
private theorem coefficient_eq_upstream {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    MukherjeeRayUnicyclic.coefficient G k = ConnectedForcingCrossingRefutation.coefficient G k := by
  classical
  unfold MukherjeeRayUnicyclic.coefficient ConnectedForcingCrossingRefutation.coefficient
  apply congrArg Finset.card
  apply Finset.ext
  intro S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    MukherjeeRayUnicyclic.connectedForcing, ConnectedForcingCrossingRefutation.connectedForcing,
    MukherjeeRayUnicyclic.IsZeroForcing, IsZeroForcing]
  constructor
  · rintro ⟨hsize, hconn, hforce⟩
    exact ⟨hsize, hconn, fun v => black_iff_upstream.mp (hforce v)⟩
  · rintro ⟨hsize, hconn, hforce⟩
    exact ⟨hsize, hconn, fun v => black_iff_upstream.mpr (hforce v)⟩

open D5.S3.Combinatorics.Graph.ZeroForcing in
private theorem polynomial_eq_upstream {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {a : V} (c : G.Walk a a) (hG : G.Connected) :
    MukherjeeRayUnicyclic.unicyclicPolynomial c hG = Unicyclic.unicyclicPolynomial c hG := by
  delta MukherjeeRayUnicyclic.unicyclicPolynomial Unicyclic.unicyclicPolynomial
  rfl

open D5.S3.Combinatorics.Graph.ZeroForcing in
theorem wishpool_solution : wishpool_target_prop := by
  intro V _ _ G hG a c hc k
  have hc' : Unicyclic.UniqueCycle c := hc
  calc
    (MukherjeeRayUnicyclic.unicyclicPolynomial c hG).coeff k =
        (Unicyclic.unicyclicPolynomial c hG).coeff k :=
      congrArg (fun p : Polynomial ℕ => p.coeff k) (polynomial_eq_upstream c hG)
    _ = ConnectedForcingCrossingRefutation.coefficient G k :=
      Unicyclic.result (G := G) (a := a) hG c hc' k
    _ = MukherjeeRayUnicyclic.coefficient G k := (coefficient_eq_upstream G k).symm
