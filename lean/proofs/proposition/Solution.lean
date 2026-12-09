-- trureturing-ref: 837f9c718ae0607cf45876459311ba4677717d22
import Target
import D5.S3.Combinatorics.Graph.ZeroForcing.Unicyclic.Polynomial

open D5.S3.Combinatorics.GeneralizedPetersen.ZeroForcingThree in
private theorem black_iff_upstream {V : Type*} {G : SimpleGraph V} {S : Set V} {v : V} :
    MukherjeeRayUnicyclic.Black G S v ↔ Black G S v := by
  constructor
  · intro hv
    induction hv with
    | seed h =>
        constructor
        exact h
    | force _ hAdj _ ihSource ihNeighbors => exact Black.force ihSource hAdj ihNeighbors
  · intro hv
    induction hv
    · exact .seed (by assumption)
    case force _ hAdj _ ihSource ihNeighbors =>
      exact .force ihSource hAdj ihNeighbors

open D5.S3.Combinatorics.Graph.ZeroForcing in
private theorem coefficient_eq_upstream {V : Type*} [Fintype V] (G : SimpleGraph V) (k : ℕ) :
    MukherjeeRayUnicyclic.coefficient G k = ConnectedForcingCrossingRefutation.coefficient G k := by
  classical
  unfold MukherjeeRayUnicyclic.coefficient ConnectedForcingCrossingRefutation.coefficient
  apply congrArg Finset.card
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and,
    MukherjeeRayUnicyclic.connectedForcing, ConnectedForcingCrossingRefutation.connectedForcing]
  constructor
  · rintro ⟨hsize, hconn, hforce⟩
    exact ⟨hsize, hconn, fun v => black_iff_upstream.mp (hforce v)⟩
  · rintro ⟨hsize, hconn, hforce⟩
    exact ⟨hsize, hconn, fun v => black_iff_upstream.mpr (hforce v)⟩

open D5.S3.Combinatorics.Graph.ZeroForcing in
theorem wishpool_solution : wishpool_target_prop := by
  intro V _ _ G hG a c hc k
  have hc' : Unicyclic.UniqueCycle c := hc
  calc
    (MukherjeeRayUnicyclic.unicyclicPolynomial c hG).coeff k =
        (Unicyclic.unicyclicPolynomial c hG).coeff k := by rfl
    _ = ConnectedForcingCrossingRefutation.coefficient G k := Unicyclic.result hG c hc' k
    _ = MukherjeeRayUnicyclic.coefficient G k := (coefficient_eq_upstream G k).symm
