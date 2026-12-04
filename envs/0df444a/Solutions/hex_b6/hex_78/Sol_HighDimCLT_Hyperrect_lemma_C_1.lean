-- Prove2me | solution 1 for HighDimCLT.Hyperrect.lemma_C_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T11:55:52.130103+00:00
-- url     : https://prove2.me/submissions/875310e8-6d86-4cc2-8c37-49f33f9c390e

import Mathlib

open MeasureTheory ProbabilityTheory Set Filter Topology

lemma lemmaC1_tail_integral (A B t : ℝ) (hA : 0 < A) (hB : 0 < B) :
    ∫⁻ x in Ioi t, ENNReal.ofReal (A * Real.exp (-x / B) * (3 * x ^ 2))
      = ENNReal.ofReal (3 * A * B * Real.exp (-t / B) * (t ^ 2 + 2 * B * t + 2 * B ^ 2)) := by
  set g : ℝ → ℝ := fun x => -(3 * A * B * Real.exp (-x / B) * (x ^ 2 + 2 * B * x + 2 * B ^ 2))
  have hderiv : ∀ x ∈ Ici t, HasDerivAt g (A * Real.exp (-x / B) * (3 * x ^ 2)) x := by
    intro x _
    have h1 : HasDerivAt (fun x : ℝ => -x / B) (-1 / B) x := by
      simpa using ((hasDerivAt_id x).neg.div_const B)
    have h2 := h1.exp
    have h3 : HasDerivAt (fun x : ℝ => x ^ 2 + 2 * B * x + 2 * B ^ 2) (2 * x + 2 * B) x := by
      exact (((hasDerivAt_pow 2 x).add ((hasDerivAt_id x).const_mul (2 * B))).add_const
        (2 * B ^ 2)).congr_deriv (by push_cast; ring)
    refine (((h2.const_mul (3 * A * B)).mul h3).neg).congr_deriv ?_
    field_simp
    ring
  have hpos : ∀ x ∈ Ioi t, 0 ≤ A * Real.exp (-x / B) * (3 * x ^ 2) := fun x _ => by positivity
  have hT : ∀ n : ℕ, Tendsto (fun x : ℝ => (x / B) ^ n * Real.exp (-(x / B))) atTop (𝓝 0) :=
    fun n => (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp (tendsto_id.atTop_div_const hB)
  have hlim : Tendsto g atTop (𝓝 0) := by
    have := (((hT 2).const_mul (B ^ 2)).add (((hT 1).const_mul (2 * B ^ 2)).add
      ((hT 0).const_mul (2 * B ^ 2)))).const_mul (-(3 * A * B))
    simp only [mul_zero, add_zero] at this
    refine this.congr (fun x => ?_)
    simp only [g, neg_div]
    field_simp
    ring
  have hint := integrableOn_Ioi_deriv_of_nonneg' hderiv hpos hlim
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos hlim
  rw [← ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_iff' measurableSet_Ioi).2
    (Eventually.of_forall hpos)), hval]
  congr 1
  simp only [g]
  ring

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ξ : Ω → ℝ) (hξm : Measurable ξ) (hξ0 : ∀ᵐ ω ∂P, 0 ≤ ξ ω)
    (A B : ℝ) (hA : 0 < A) (hB : 0 < B)
    (htail : ∀ x : ℝ, 0 ≤ x → P.real {ω | x < ξ ω} ≤ A * Real.exp (-x / B))
    (t : ℝ) (ht : 0 ≤ t) :
    ∫⁻ ω, ENNReal.ofReal (if t < ξ ω then ξ ω ^ 3 else 0) ∂P
      ≤ ENNReal.ofReal (6 * A * (t + B) ^ 3 * Real.exp (-t / B)) := by
  set η : Ω → ℝ := fun ω => if t < ξ ω then ξ ω else 0 with hη
  have hηm : Measurable η := Measurable.ite (measurableSet_lt measurable_const hξm) hξm measurable_const
  have hη0 : 0 ≤ᵐ[P] η := by
    filter_upwards [hξ0] with ω h
    simp only [η, Pi.zero_apply]
    split_ifs <;> simp [h]
  have hcongr : (fun ω => ENNReal.ofReal (if t < ξ ω then ξ ω ^ 3 else 0))
      = fun ω => ENNReal.ofReal (∫ x in (0:ℝ)..η ω, 3 * x ^ 2) := by
    funext ω
    rw [intervalIntegral.integral_const_mul, integral_pow]
    congr 1
    simp only [η]
    split_ifs <;> ring
  have hcont : Continuous fun x : ℝ => 3 * x ^ 2 := by fun_prop
  rw [hcongr, lintegral_comp_eq_lintegral_meas_lt_mul P hη0 hηm.aemeasurable
    (fun _ _ => hcont.intervalIntegrable _ _) (Eventually.of_forall fun x => by positivity)]
  have hmeas : ∀ x > 0, P {a | x < η a} ≤ ENNReal.ofReal (A * Real.exp (-(max x t) / B)) := by
    intro x hx
    have : {a | x < η a} = {a | max x t < ξ a} := by
      ext a
      simp only [η, mem_ofPred_eq, max_lt_iff]
      split_ifs with h
      · exact ⟨fun h' => ⟨h', h⟩, fun h' => h'.1⟩
      · exact ⟨fun h' => absurd h' (not_lt.2 hx.le), fun h' => absurd h'.2 h⟩
    rw [this, ← ofReal_measureReal]
    exact ENNReal.ofReal_le_ofReal (htail _ (le_max_of_le_right ht))
  set f : ℝ → ENNReal := fun x => ENNReal.ofReal (A * Real.exp (-(max x t) / B) * (3 * x ^ 2))
  have h1 : ∫⁻ x in Ioc 0 t, f x ≤ ENNReal.ofReal (A * Real.exp (-t / B) * (3 * t ^ 2)) * ENNReal.ofReal t := by
    calc ∫⁻ x in Ioc 0 t, f x ≤ ∫⁻ x in Ioc 0 t, ENNReal.ofReal (A * Real.exp (-t / B) * (3 * t ^ 2)) := by
          refine setLIntegral_mono' measurableSet_Ioc (fun x hx => ?_)
          simp only [f, max_eq_right hx.2]
          apply ENNReal.ofReal_le_ofReal
          have : x ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hx.1.le hx.2 2
          gcongr
      _ = _ := by rw [setLIntegral_const, Real.volume_Ioc, sub_zero]
  have h2 : ∫⁻ x in Ioi t, f x = ENNReal.ofReal (3 * A * B * Real.exp (-t / B) * (t ^ 2 + 2 * B * t + 2 * B ^ 2)) := by
    rw [← lemmaC1_tail_integral A B t hA hB]
    refine setLIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    simp only [f, max_eq_left (mem_Ioi.mp hx).le]
  have hE := Real.exp_pos (-t / B)
  calc ∫⁻ x in Ioi 0, P {a | x < η a} * ENNReal.ofReal (3 * x ^ 2)
      ≤ ∫⁻ x in Ioi 0, f x := by
        refine setLIntegral_mono' measurableSet_Ioi (fun x hx => ?_)
        simp only [f]
        rw [ENNReal.ofReal_mul (p := A * Real.exp (-(max x t) / B)) (by positivity)]
        exact mul_le_mul_of_nonneg_right (hmeas x hx) bot_le
    _ ≤ ∫⁻ x in Ioc 0 t ∪ Ioi t, f x := by
        refine lintegral_mono_set (fun x hx => ?_)
        by_cases hxt : x ≤ t
        · exact Or.inl ⟨hx, hxt⟩
        · exact Or.inr (not_le.1 hxt)
    _ ≤ (∫⁻ x in Ioc 0 t, f x) + ∫⁻ x in Ioi t, f x := lintegral_union_le _ _ _
    _ ≤ _ := by
        rw [h2]
        refine (add_le_add h1 le_rfl).trans ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        have key : A * Real.exp (-t / B) * (3 * t ^ 2) * t
            + 3 * A * B * Real.exp (-t / B) * (t ^ 2 + 2 * B * t + 2 * B ^ 2)
            = A * Real.exp (-t / B) * (3 * t ^ 3 + 3 * B * t ^ 2 + 6 * B ^ 2 * t + 6 * B ^ 3) := by ring
        rw [key]
        have : 3 * t ^ 3 + 3 * B * t ^ 2 + 6 * B ^ 2 * t + 6 * B ^ 3 ≤ 6 * (t + B) ^ 3 := by
          nlinarith [mul_nonneg ht hB.le, mul_nonneg (mul_nonneg ht ht) hB.le, mul_nonneg (mul_nonneg ht hB.le) hB.le, pow_nonneg ht 3]
        calc A * Real.exp (-t / B) * (3 * t ^ 3 + 3 * B * t ^ 2 + 6 * B ^ 2 * t + 6 * B ^ 3)
            ≤ A * Real.exp (-t / B) * (6 * (t + B) ^ 3) := by gcongr
          _ = _ := by ring
