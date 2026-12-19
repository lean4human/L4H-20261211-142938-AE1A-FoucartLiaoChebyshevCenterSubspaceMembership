import Target

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  let H := EuclideanSpace ℝ (Fin 2)
  let Y := EuclideanSpace ℝ (Fin 1)
  let Plin : H →ₗ[ℝ] H :=
    { toFun := fun x => WithLp.toLp 2 (fun i : Fin 2 =>
        if i = 0 then 5 * x 0 - 4 * x 1 else 3 * x 1)
      map_add' := by
        intro a b; ext i; fin_cases i
        · change 5 * (a.ofLp 0 + b.ofLp 0) - 4 * (a.ofLp 1 + b.ofLp 1) = (5 * a.ofLp 0 - 4 * a.ofLp 1) + (5 * b.ofLp 0 - 4 * b.ofLp 1); ring
        · change 3 * (a.ofLp 1 + b.ofLp 1) = 3 * a.ofLp 1 + 3 * b.ofLp 1; ring
      map_smul' := by
        intro r a; ext i; fin_cases i
        · change 5 * (r * a.ofLp 0) - 4 * (r * a.ofLp 1) = r * (5 * a.ofLp 0 - 4 * a.ofLp 1); ring
        · change 3 * (r * a.ofLp 1) = r * (3 * a.ofLp 1); ring }
  let P : H →L[ℝ] H := Plin.toContinuousLinearMap
  let Llin : H →ₗ[ℝ] Y :=
    { toFun := fun x => WithLp.toLp 2 (fun _ : Fin 1 => x 0)
      map_add' := by intro a b; ext i; rfl
      map_smul' := by intro r a; ext i; rfl }
  let Λ : H →L[ℝ] Y := Llin.toContinuousLinearMap
  let y : Y := WithLp.toLp 2 (fun _ : Fin 1 => (20 : ℝ))
  let ε : ℝ := 15
  let c : H := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then (5 : ℝ) else 4)
  have hP_norm_sq : ∀ x : H, ‖P x‖ ^ 2 = (5 * x 0 - 4 * x 1) ^ 2 + (3 * x 1) ^ 2 := by
    intro x
    rw [EuclideanSpace.norm_sq_eq]
    simp [P, Plin, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  have hL_norm_sq : ∀ x : H, ‖y - Λ x‖ ^ 2 = (20 - x 0) ^ 2 := by
    intro x
    rw [EuclideanSpace.norm_sq_eq]
    simp [y, Λ, Llin, Real.norm_eq_abs, sq_abs]; rfl
  have hc_mem : ‖P c‖ ≤ ε ∧ ‖y - Λ c‖ ≤ ε := by
    constructor
    · have h1 : ‖P c‖ ^ 2 ≤ ε ^ 2 := by
        rw [hP_norm_sq]
        simp [c, ε]; norm_num
      nlinarith [norm_nonneg (P c)]
    · have h1 : ‖y - Λ c‖ ^ 2 ≤ ε ^ 2 := by
        rw [hL_norm_sq]
        simp [c, ε]; norm_num
      nlinarith [norm_nonneg (y - Λ c)]
  have hC_eq : ∀ f : H, (‖P f‖ ≤ ε ∧ ‖y - Λ f‖ ≤ ε) → f = c := by
    intro f ⟨hPf, hLf⟩
    have h1 : (5 * f 0 - 4 * f 1) ^ 2 + (3 * f 1) ^ 2 ≤ 225 := by
      have : ‖P f‖ ^ 2 ≤ ε ^ 2 := by nlinarith [norm_nonneg (P f)]
      rw [hP_norm_sq] at this
      dsimp [ε] at this
      linarith
    have h2 : (20 - f 0) ^ 2 ≤ 225 := by
      have : ‖y - Λ f‖ ^ 2 ≤ ε ^ 2 := by nlinarith [norm_nonneg (y - Λ f)]
      rw [hL_norm_sq] at this
      dsimp [ε] at this
      linarith
    have hf0 : f 0 = 5 := by
      nlinarith [sq_nonneg (4 * f.ofLp 0 - 5 * f.ofLp 1)]
    have hf1 : f 1 = 4 := by
      nlinarith [sq_nonneg (4 * f.ofLp 0 - 5 * f.ofLp 1)]
    ext i
    fin_cases i
    · simpa [c] using hf0
    · simpa [c] using hf1
  have hC_ne : ({f : H | ‖P f‖ ≤ ε ∧ ‖y - Λ f‖ ≤ ε} : Set H).Nonempty := ⟨c, hc_mem⟩
  have hC_bdd : Bornology.IsBounded ({f : H | ‖P f‖ ≤ ε ∧ ‖y - Λ f‖ ≤ ε} : Set H) := by
    rw [Metric.isBounded_iff_subset_closedBall c]
    refine ⟨0, fun f hf => ?_⟩
    rw [hC_eq f hf]
    simp
  have hC_cheb : ∀ (z : H) (r : ℝ),
      (∀ f ∈ ({f : H | ‖P f‖ ≤ ε ∧ ‖y - Λ f‖ ≤ ε} : Set H), ‖f - z‖ ≤ r) →
      ∀ f ∈ ({f : H | ‖P f‖ ≤ ε ∧ ‖y - Λ f‖ ≤ ε} : Set H), ‖f - c‖ ≤ r := by
    intro z r hzr f hf
    rw [hC_eq f hf]
    have hcz := hzr c hc_mem
    have h0 : 0 ≤ ‖c - z‖ := norm_nonneg _
    simpa using le_trans h0 hcz
  obtain ⟨v, w, hPv, hcvw⟩ := h H 1 P Λ y ε (by norm_num [ε]) hC_ne hC_bdd c hC_cheb
  have hv0 : v = 0 := by
    have hsq : ‖P v‖ ^ 2 = 0 := by rw [hPv]; simp
    rw [hP_norm_sq] at hsq
    have hv1 : v 1 = 0 := by nlinarith
    have hv0' : v 0 = 0 := by nlinarith
    ext i; fin_cases i
    · simpa using hv0'
    · simpa using hv1
  let e1 : H := WithLp.toLp 2 (fun i : Fin 2 => if i = 0 then (0 : ℝ) else 1)
  have hLe1 : Λ e1 = 0 := by
    ext i; simp [Λ, Llin, e1]
  have hinner : @inner ℝ H _ (Λ.adjoint w) e1 = 0 := by
    rw [ContinuousLinearMap.adjoint_inner_left, hLe1, inner_zero_right]
  have hc_inner : @inner ℝ H _ c e1 = 4 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp [c, e1, dotProduct, Fin.sum_univ_two]
  rw [hcvw, hv0, zero_add] at hc_inner
  linarith
