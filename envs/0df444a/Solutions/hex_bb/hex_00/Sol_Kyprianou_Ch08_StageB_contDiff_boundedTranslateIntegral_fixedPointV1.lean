-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.contDiff_boundedTranslateIntegral_fixedPointV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:36:19.821112+00:00
-- url     : https://prove2.me/submissions/103836cb-e71e-4859-9919-47fef1660071

import Definitions.hex_f7.hex_37.Def_Kyprianou_Ch08_CausalSmoothnessOperators_v1
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convolution
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Theorems.hex_16.hex_d5.Thm_Kyprianou_Ch08_StageB_continuousBoundedFixedPoint_contDiffV1
import Theorems.hex_9c.hex_5f.Thm_Kyprianou_Ch08_StageB_boundedTranslateIntegral_contDiff_and_boundsV1
import Theorems.hex_35.hex_0d.Thm_Kyprianou_Ch08_StageB_boundedTranslateIntegral_propertiesV1

open MeasureTheory Set Filter Function Metric Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology ContDiff Convolution
set_option autoImplicit false

theorem solution
    (H g v : ℝ → ℝ) (n : ℕ) (M : ℝ) (C : ℕ → ℝ)
    (hH : Integrable H volume) (hHm : Measurable H) (hHmass : (∫ x : ℝ, ‖H x‖) < 1)
    (hvc : Continuous v) (hvb : ∀ x, ‖v x‖ ≤ M)
    (hg : ContDiff ℝ n g) (hgb : ∀ j ≤ n, ∀ x, ‖iteratedDeriv j g x‖ ≤ C j)
    (hfix : v = g + boundedTranslateIntegralV1 H v) :
    ContDiff ℝ n v := by
  apply continuousBoundedFixedPoint_contDiffV1 (boundedTranslateIntegralV1 H) v g n
    (∫ x : ℝ, ‖H x‖) M C (integral_nonneg fun x => norm_nonneg _) hHmass _ _ _
    hvc hvb hg hgb hfix
  · intro f h hf hh hfBd hhBd
    obtain ⟨A,hfBd⟩ := hfBd
    obtain ⟨B,hhBd⟩ := hhBd
    funext x
    have hfi := (boundedTranslateIntegral_propertiesV1 H f A hH hHm hf hfBd).1 x
    have hhi := (boundedTranslateIntegral_propertiesV1 H h B hH hHm hh hhBd).1 x
    simp only [boundedTranslateIntegralV1, Pi.sub_apply, mul_sub]
    exact integral_sub hfi hhi
  · exact fun f B hf hB => (boundedTranslateIntegral_propertiesV1 H f B hH hHm hf hB).2.symm
  · exact fun f B hf hB => boundedTranslateIntegral_contDiff_and_boundsV1 H f n B hH hHm hf hB

