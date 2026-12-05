-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_two_sided_exit_finite
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:38:45.100466+00:00
-- url     : https://prove2.me/submissions/54378c73-d17d-49c6-8ab0-fdbde583c130

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_5c.hex_34.Thm_Kyprianou_Ch08_StageB_source_result8_7_v2
import Theorems.hex_03.hex_ea.Thm_Kyprianou_Ch08_StageB_finite_exit_of_finite_killed_occupation
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Set Filter Topology MeasureTheory ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem solution (Ω : Type) [m : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (D : SpectrallyNegativeModel Ω P)
    (ψ : ℝ → ℝ) (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (W : ℝ → ℝ → ℝ) (hW : HasSourceScaleFamily ψ W)
    (r b : ℝ) (hb : 0 < b) (hr : 0 ≤ r) (hrb : r ≤ b) :
    ∀ᵐ w ∂P, min (tauMinus (shifted D.X r) 0 w) (tauPlus (shifted D.X r) b w) ≠ ⊤ := by
  have hq := hW 0 le_rfl
  let f := W 0
  let Y := shifted D.X r
  let τ : Ω → ℝ≥0∞ := fun w => min (tauMinus Y 0 w) (tauPlus Y b w)
  obtain ⟨U,hU,hUeq⟩ := source_result8_7_v2 Ω P D ψ W hψ hW 0 b r le_rfl hb hr hrb
  let C := f r * f b / f b
  have hfn : ∀ y, 0 ≤ f y := hq.2.2.1
  have hmon : MonotoneOn f (Ici (0 : ℝ)) := hq.2.2.2.2.1
  have hu (y) (hy : y ∈ Icc (0 : ℝ) b) : killedIntervalDensity f b r y ≤ C := by
    have hy0 : 0 ≤ b - y := sub_nonneg.mpr hy.2
    have hyb : b - y ≤ b := sub_le_self _ hy.1
    have hbd : f (b - y) ≤ f b := hmon hy0 hb.le hyb
    unfold killedIntervalDensity C
    exact (sub_le_self _ (hfn _)).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbd (hfn _)) (hfn _))
  have hm : U univ < ⊤ := by
    rw [hUeq, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc
      (∫⁻ y, ENNReal.ofReal (killedIntervalDensity f b r y) ∂volume.restrict (Icc 0 b)) ≤
          ∫⁻ _ : ℝ, ENNReal.ofReal C ∂volume.restrict (Icc (0 : ℝ) b) := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
        exact ENNReal.ofReal_le_ofReal (hu y hy)
      _ < ⊤ := by
        rw [lintegral_const, Measure.restrict_apply_univ]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (isCompact_Icc.measure_lt_top)
  have hocc := hU.2.2 univ MeasurableSet.univ
  have hocc' : U univ = ∫⁻ t : ℝ≥0, P {w | (t : ℝ≥0∞) < τ w} ∂positiveTimeLebesgue := by
    refine hocc.trans (lintegral_congr fun t => ?_)
    simp only [zero_mul, neg_zero, Real.exp_zero, ENNReal.ofReal_one, one_mul,
      Set.mem_univ, and_true]
    rfl
  have hcal : positiveTimeLebesgue univ = ⊤ := by
    rw [positiveTimeLebesgue, Measure.map_apply measurable_real_toNNReal MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply_univ, Real.volume_Ici]
  exact finite_exit_of_finite_killed_occupation P positiveTimeLebesgue hcal (id : ℝ≥0 → ℝ≥0) τ
    (hocc' ▸ hm)
