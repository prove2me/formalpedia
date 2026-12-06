-- Prove2me | solution 1 for Kyprianou.Ch09.B1.sourceRussianTailOccupationV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T21:23:26.484648+00:00
-- url     : https://prove2.me/submissions/3351dc44-8137-4aef-a34a-ca6e44257280

import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Theorems.hex_33.hex_65.Thm_Kyprianou_Ch09_McKean_stoppedPathProductKernel
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Theorems.hex_69.hex_bf.Thm_AvramDividend_Classical_avram_ws01e_b_expMeasure_strict_survival_real
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal

/-- Deterministic memorylessness of the real exponential clock, with an
unconditional survival factor and arbitrary nonnegative measurable payoff. -/
private theorem expTailShift (q T : ℝ) (hq : 0 < q) (hT : 0 ≤ T)
    (G : ℝ → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ t in Ioi T, G (t-T) ∂expMeasure q) =
      ENNReal.ofReal (Real.exp (-q*T)) * ∫⁻ t, G t ∂expMeasure q := by
  let ν := expMeasure q
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_expMeasure hq
  let μ := (ν.restrict (Ioi T)).map (fun t => t-T)
  let c := ENNReal.ofReal (Real.exp (-q*T))
  let η := c • ν
  have hmap : Measurable (fun t : ℝ => t-T) := measurable_id.sub_const _
  have hsurv (y : ℝ) (hy : 0 ≤ y) : ν (Ioi y) = ENNReal.ofReal (Real.exp (-q*y)) := by
    simpa only [neg_mul] using
      AvramDividend.Classical.avram_ws01e_b_expMeasure_strict_survival_real q y hq hy
  have hsurvMax (y : ℝ) : ν (Ioi y) = ENNReal.ofReal (Real.exp (-q*max y 0)) := by
    by_cases hy : 0 ≤ y
    · rw [max_eq_left hy, hsurv y hy]
    · have hy' : y ≤ 0 := (lt_of_not_ge hy).le
      have h0 : ν (Ioi 0) = 1 := by simpa using hsurv 0 le_rfl
      rw [max_eq_right hy']
      simp only [mul_zero, Real.exp_zero, ENNReal.ofReal_one]
      exact le_antisymm prob_le_one (h0 ▸ measure_mono (Ioi_subset_Ioi_iff.mpr hy'))
  have hμU : μ univ = c := by
    simp only [μ, Measure.map_apply hmap MeasurableSet.univ, preimage_univ, Measure.restrict_apply_univ]
    exact hsurv T hT
  have hηU : η univ = c := by simp [η]
  haveI : IsFiniteMeasure μ := ⟨by rw [hμU]; exact ENNReal.ofReal_lt_top⟩
  haveI : IsFiniteMeasure η := ⟨by rw [hηU]; exact ENNReal.ofReal_lt_top⟩
  have hTail (y : ℝ) : μ (Ioi y) = η (Ioi y) := by
    have hpre : (fun t : ℝ => t-T) ⁻¹' Ioi y ∩ Ioi T = Ioi (T + max y 0) := by
      ext u
      change (y < u-T ∧ T < u) ↔ T + max y 0 < u
      rw [add_max, add_zero, max_lt_iff]
      constructor
      · rintro ⟨hy,hT'⟩
        exact ⟨by linarith,hT'⟩
      · rintro ⟨hy,hT'⟩
        exact ⟨by linarith,hT'⟩
    have hTy : 0 ≤ T + max y 0 := add_nonneg hT (le_max_right _ _)
    rw [show μ (Ioi y) = ν ((fun t : ℝ => t-T) ⁻¹' Ioi y ∩ Ioi T) from by
      rw [show μ = _ from rfl, Measure.map_apply hmap measurableSet_Ioi,
        Measure.restrict_apply (hmap measurableSet_Ioi)], hpre, hsurv _ hTy]
    rw [show η (Ioi y) = c * ν (Ioi y) from rfl, hsurvMax y]
    dsimp [c]
    rw [← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
    congr 2
    ring
  have hEq : μ = η := by
    refine Measure.ext_of_Ioc_finite μ η (hμU.trans hηU.symm) ?_
    intro a b hab
    rw [← Ioi_sdiff_Ioi, measure_sdiff (Ioi_subset_Ioi_iff.mpr hab.le) measurableSet_Ioi.nullMeasurableSet,
      measure_sdiff (Ioi_subset_Ioi_iff.mpr hab.le) measurableSet_Ioi.nullMeasurableSet, hTail a, hTail b] <;> exact measure_ne_top _ _
  change (∫⁻ t in Ioi T, G (t-T) ∂ν) = c * ∫⁻ t, G t ∂ν
  rw [← lintegral_map hG hmap]
  change (∫⁻ t, G t ∂μ) = _
  rw [hEq, show η = c • ν from rfl, lintegral_smul_measure, smul_eq_mul]

/-- The original-measure expectation over exponential times strictly
after a source stop is the expected discounted candidate, once the
actual path restart, the stopped-state product law, and the fresh
clock formula are known. No Esscher law or sign condition on ψ(1). -/
theorem solution
    {Ω A S : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace S]
    (P : Measure Ω) (ρ : Measure S) [SFinite ρ]
    (U : Ω → A) (Z : Ω → S) (hU : AEMeasurable U P) (hZ : AEMeasurable Z P)
    (hLaw : P.map (fun w => (U w,Z w)) = (P.map U).prod ρ)
    (q : ℝ) (hq : 0 < q) (T : A → ℝ≥0) (hTm : Measurable T)
    (B : A → ℝ≥0∞) (hBm : Measurable B)
    (H : (A × S) × ℝ → ℝ≥0∞) (hHm : Measurable H)
    (K : Ω → ℝ → ℝ≥0∞) (v : A → ℝ≥0∞)
    (hRestart : ∀ᵐ w ∂P, ∀ t > (T (U w) : ℝ),
      K w t = B (U w) * H ((U w,Z w), t - (T (U w) : ℝ)))
    (hFresh : ∀ᵐ w ∂P, (∫⁻ y, ∫⁻ e, H ((U w,y),e) ∂expMeasure q ∂ρ) = v (U w)) :
    (∫⁻ w, ∫⁻ t in Ioi (T (U w) : ℝ), K w t ∂expMeasure q ∂P) =
      ∫⁻ w, (ENNReal.ofReal (Real.exp (-q * (T (U w) : ℝ))) * B (U w)) * v (U w) ∂P := by
  let ν := expMeasure q
  haveI : IsProbabilityMeasure ν := isProbabilityMeasure_expMeasure hq
  let C : A → ℝ≥0∞ := fun a => ENNReal.ofReal (Real.exp (-q * (T a : ℝ))) * B a
  have hCm : Measurable C :=
    (Real.continuous_exp.measurable.comp (hTm.coe_nnreal_real.const_mul _)).ennreal_ofReal.mul hBm
  have hEq :
      (∫⁻ w, ∫⁻ t in Ioi (T (U w) : ℝ), K w t ∂ν ∂P) =
        ∫⁻ w, C (U w) * (∫⁻ t, H ((U w,Z w),t) ∂ν) ∂P := by
    apply lintegral_congr_ae
    filter_upwards [hRestart] with w hw
    let a := (T (U w) : ℝ)
    let f : ℝ → ℝ≥0∞ := fun t => H ((U w,Z w),t)
    have hf : Measurable f := hHm.comp (measurable_const.prodMk measurable_id)
    calc
      (∫⁻ t in Ioi a, K w t ∂ν) = ∫⁻ t in Ioi a, B (U w) * f (t-a) ∂ν := by
        apply setLIntegral_congr_fun measurableSet_Ioi
        intro t ht
        exact hw t ht
      _ = B (U w) * ∫⁻ t in Ioi a, f (t-a) ∂ν :=
        lintegral_const_mul _ (hf.comp (measurable_id.sub_const _))
      _ = C (U w) * ∫⁻ t, f t ∂ν := by
        rw [expTailShift q a hq (T (U w)).2 f hf]
        simp only [C, a, ν]
        ac_rfl
  rw [hEq, Kyprianou.Ch09.McKean.stoppedPathProductKernel P ρ ν U Z hU hZ hLaw C hCm H hHm]
  apply lintegral_congr_ae
  filter_upwards [hFresh] with w hw
  rw [hw]
