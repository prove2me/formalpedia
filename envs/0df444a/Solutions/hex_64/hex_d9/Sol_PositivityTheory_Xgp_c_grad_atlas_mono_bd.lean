-- Prove2me | solution 1 for PositivityTheory.Xgp.c_grad_atlas.mono_bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:58:51.383582+00:00
-- url     : https://prove2.me/submissions/4297e226-b3ad-4b41-87e8-6fa643e03ea1

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_d8.hex_8f.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCGradAtlas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_grad_atlas
namespace PositivityTheory.Xgp.c_grad_atlas
theorem _root_.solution {r a c C t : ℝ} (hr : 1 ≤ r) (ha : 0 ≤ a) (ht : t ≤ c * r ^ c)
    (h1 : a * |c| ≤ C) (h2 : |c| ≤ C) : a * t ≤ C * r ^ C := by
  have hC : 0 ≤ C := le_trans (abs_nonneg c) h2
  have hr0 : 0 < r := by linarith
  have hrC : 0 < r ^ C := Real.rpow_pos_of_pos hr0 C
  have hrc0 : 0 < r ^ c := Real.rpow_pos_of_pos hr0 c
  have h3 : a * t ≤ a * (c * r ^ c) := mul_le_mul_of_nonneg_left ht ha
  rcases le_or_gt 0 c with hc | hc
  · have hcC : c ≤ C := le_trans (le_abs_self c) h2
    have hrc : r ^ c ≤ r ^ C := Real.rpow_le_rpow_of_exponent_le hr hcC
    have hac : a * c ≤ C := by
      rw [abs_of_nonneg hc] at h1
      exact h1
    calc a * t ≤ a * (c * r ^ c) := h3
      _ = (a * c) * r ^ c := by ring
      _ ≤ C * r ^ c := mul_le_mul_of_nonneg_right hac hrc0.le
      _ ≤ C * r ^ C := mul_le_mul_of_nonneg_left hrc hC
  · have h4 : c * r ^ c ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc.le hrc0.le
    have h5 : a * (c * r ^ c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ha h4
    nlinarith [mul_nonneg hC hrC.le]
end PositivityTheory.Xgp.c_grad_atlas
