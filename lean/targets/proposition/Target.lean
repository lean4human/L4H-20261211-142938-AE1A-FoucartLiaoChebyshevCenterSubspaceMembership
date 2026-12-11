import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (m : ℕ) (P : H →L[ℝ] H) (Λ : H →L[ℝ] EuclideanSpace ℝ (Fin m))
    (y : EuclideanSpace ℝ (Fin m)) (ε : ℝ), 0 < ε →
    let C : Set H := {f | ‖P f‖ ≤ ε ∧ ‖y - Λ f‖ ≤ ε}
    C.Nonempty → Bornology.IsBounded C →
    ∀ c : H,
      (∀ z : H, ∀ r : ℝ, (∀ f ∈ C, ‖f - z‖ ≤ r) → ∀ f ∈ C, ‖f - c‖ ≤ r) →
      ∃ (v : H) (w : EuclideanSpace ℝ (Fin m)), P v = 0 ∧ c = v + Λ.adjoint w
