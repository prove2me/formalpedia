-- Prove2me | solution 1 for Kyprianou.Ch05.levyCosineDeficitMeanSmallV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:47:42.870911+00:00
-- url     : https://prove2.me/submissions/a6edf960-965d-40ee-b209-950e270f3df1

import Mathlib
import Theorems.hex_19.hex_63.Thm_Kyprianou_Ch05_cosineExponentialMixedSmallMeanUniformV2
import Theorems.hex_3e.hex_25.Thm_Kyprianou_Ch05_infiniteSigmaFiniteLargeRestrictionV1
import Theorems.hex_19.hex_44.Thm_Kyprianou_Ch05_finiteRestrictionNormalisedProbabilityV1
import Theorems.hex_49.hex_1f.Thm_Kyprianou_Ch05_cosineExponentialNormalisedRestrictionBoundV1
open MeasureTheory Filter Set Function
open scoped ENNReal
set_option autoImplicit false
theorem solution
    (ν : Measure ℝ) [SigmaFinite ν] (hinf : ν univ = ⊤) (hzero : ν {0} = 0)
    (hi : ∀ u : ℝ, Integrable (fun z => 1 - Real.cos (u * z)) ν)
    (t : ℝ) (ht : 0 < t) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ R : ℝ, ∀ U : ℝ, R ≤ U →
      (∫⁻ u in Icc (0 : ℝ) U,
        ENNReal.ofReal (Real.exp (-2 * t * (∫ z, 1 - Real.cos (u * z) ∂ν))) ∂volume) *
          (ENNReal.ofReal U)⁻¹ ≤ ε := by
  obtain ⟨M, hM, hmean⟩ := Kyprianou.Ch05.cosineExponentialMixedSmallMeanUniformV2 t ht ε hε
  obtain ⟨s, hs, hmass, hfin⟩ := Kyprianou.Ch05.infiniteSigmaFiniteLargeRestrictionV1
    ν hinf (ENNReal.ofReal M) ENNReal.ofReal_lt_top
  have h0 : ν s ≠ 0 := ne_of_gt ((ENNReal.ofReal_pos.mpr hM).trans hmass)
  let μ : Measure ℝ := (ν s)⁻¹ • ν.restrict s
  let m := (ν s).toReal
  letI : IsProbabilityMeasure μ :=
    Kyprianou.Ch05.finiteRestrictionNormalisedProbabilityV1 ν s h0 hfin.ne
  have hMle : M ≤ m := by
    have h := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hfin.ne).mpr hmass
    rw [ENNReal.toReal_ofReal hM.le] at h
    exact h.le
  have hμzero : μ {0} = 0 := by
    have hz := measure_mono_null (μ := ν) (show {0} ∩ s ⊆ ({0} : Set ℝ) from inter_subset_left) hzero
    dsimp [μ]
    rw [Measure.restrict_apply (measurableSet_singleton _), hz, mul_zero]
  obtain ⟨R, hR⟩ := hmean μ hμzero m hMle
  refine ⟨R, fun U hU => ?_⟩
  have hp (u : ℝ) :
      ENNReal.ofReal (Real.exp (-2 * t * (∫ z, 1 - Real.cos (u*z) ∂ν))) ≤
        ∫⁻ z, ENNReal.ofReal (Real.exp (-2 * t * (m * (1 - Real.cos (u*z))))) ∂μ := by
    have hJ := Kyprianou.Ch05.cosineExponentialNormalisedRestrictionBoundV1
      ν s h0 hfin.ne t ht.le u (hi u)
    have hI : Integrable (fun z => Real.exp (-2*t*(m*(1-Real.cos (u*z))))) μ := by
      refine Integrable.of_bound (by fun_prop) 1 ?_
      filter_upwards with z
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact (Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg
        (by linarith : -2 * t ≤ 0)
        (mul_nonneg (hM.le.trans hMle) (sub_nonneg.mpr (Real.cos_le_one _))))).trans_eq Real.exp_zero
    rw [← ofReal_integral_eq_lintegral_ofReal hI
      (Eventually.of_forall fun z => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal hJ
  exact (mul_le_mul_left (lintegral_mono hp) _).trans (hR U hU)

