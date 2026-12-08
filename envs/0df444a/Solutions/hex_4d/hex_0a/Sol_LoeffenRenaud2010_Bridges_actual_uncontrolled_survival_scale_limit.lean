-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.actual_uncontrolled_survival_scale_limit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T10:58:34.370637+00:00
-- url     : https://prove2.me/submissions/9cb82f09-88b5-4d40-bcd7-b47319738d33

import Theorems.hex_6c.hex_38.Thm_LoeffenRenaud2010_Bridges_actual_avram_lower_exit_esscher_strip
import Theorems.hex_f6.hex_35.Thm_LoeffenRenaud2010_Bridges_actual_no_dividend_ruin_late_for_large_reserve
import Theorems.hex_60.hex_67.Thm_LoeffenRenaud2010_Bridges_discounted_deficit_vanishing_dct
import Theorems.hex_1a.hex_2f.Thm_LoeffenRenaud2010_Bridges_actual_avram_no_dividend_terminal_geometry
import Theorems.hex_37.hex_97.Thm_LoeffenRenaud2010_Bridges_no_dividend_ruin_is_chapter_eight_lower_clock
import Theorems.hex_bb.hex_fb.Thm_AvramDividend_Classical_ruinTime_measurable
import Theorems.hex_3e.hex_c0.Thm_AvramDividend_Classical_levy_laplace_exponent_convexOn_nonnegative
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Mathlib.Tactic.Ring

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (q φ : ℝ) (hq : 0 < q) (hφ : 0 < φ)
    (hr : IsGreatest {r : ℝ | 0 ≤ r ∧ X.ψ r = q} φ)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W) :
    Tendsto (fun x : ℝ =>
      1 + q * LoeffenRenaud2010.integratedScale W x - (q/φ)*W x) atTop (𝓝 0) := by
  letI : IsProbabilityMeasure P := X.isProbability
  let D : ℝ≥0 → Ω → ℝ := fun _ _ => 0
  let F (x : ℝ) (w : Ω) : ℝ := if ruinTime X x D w = ⊤ then 0 else
        Real.exp (-q*(ruinTime X x D w).toReal)
  have hc := AvramDividend.Classical.levy_laplace_exponent_convexOn_nonnegative X
  have hz : X.ψ 0 = 0 := by simp [SpectrallyNegativeLevy.ψ,laplaceExponent]
  have hm (x : ℝ) (hx : 0 ≤ x) : Measurable (F x) := by
    have H := (LoeffenRenaud2010.Bridges.actual_avram_no_dividend_terminal_geometry X x q hx).1.1.1
    have hτ : Measurable (ruinTime X x D) := AvramDividend.Classical.ruinTime_measurable X x D H
    exact Measurable.ite (hτ (measurableSet_singleton _)) measurable_const
      (Real.continuous_exp.measurable.comp ((ENNReal.measurable_toReal.comp hτ).const_mul (-q)))
  have hb (x : ℝ) (w : Ω) : ‖F x w‖ ≤ 1 := by
    unfold F
    split_ifs
    · simp
    · rw [Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _),Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq.le) ENNReal.toReal_nonneg
  have hLim : Tendsto (fun x : ℝ => ∫ w, F x w ∂P) atTop (𝓝 0) := by
    apply LoeffenRenaud2010.Bridges.discounted_deficit_vanishing_dct P F (fun _ => 1)
      (integrable_const _) (fun x hx => (hm x hx).aestronglyMeasurable)
      (fun x _ => ae_of_all _ (hb x)) q hq
    refine ae_of_all _ ?_
    intro w t ht
    filter_upwards [LoeffenRenaud2010.Bridges.actual_no_dividend_ruin_late_for_large_reserve X w t.toNNReal] with x hx
    unfold F
    split_ifs with h
    · simp [Real.exp_nonneg]
    · rw [mul_one,Real.norm_eq_abs,abs_of_nonneg (Real.exp_nonneg _)]
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonpos_left
        (by simpa [Real.coe_toNNReal t ht] using ENNReal.toReal_mono h hx)
        (neg_nonpos.mpr hq.le)
  apply hLim.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  have H := LoeffenRenaud2010.Bridges.actual_avram_lower_exit_esscher_strip X q φ hq hφ hr hc hz W hW x 0 hx le_rfl hφ
  have hEq : Kyprianou.Ch08.StageB.downEsscherPayoff X.X q 0 x = F x := by
    funext w
    unfold Kyprianou.Ch08.StageB.downEsscherPayoff
    rw [← LoeffenRenaud2010.Bridges.no_dividend_ruin_is_chapter_eight_lower_clock X x hx w]
    change (match ruinTime X x D w with
      | ⊤ => 0
      | (t : ℝ≥0) => Real.exp (-q*(t : ℝ)+0*(X.X t w+x))) = _
    cases hT : ruinTime X x D w using ENNReal.recTopCoe with
    | top => simp [F,hT]; rfl
    | coe t => simp [F,hT]
  rw [← hEq]
  simpa [LoeffenRenaud2010.integratedScale,hz] using H
