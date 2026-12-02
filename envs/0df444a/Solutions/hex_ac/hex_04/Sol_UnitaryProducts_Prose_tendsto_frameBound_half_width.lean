-- Prove2me | solution 1 for UnitaryProducts.Prose.tendsto_frameBound_half_width
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:36:17.274674+00:00
-- url     : https://prove2.me/submissions/df60c44b-bb32-4b7c-955e-3d907876c6d2

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Theorems.hex_ee.hex_45.Thm_UnitaryProducts_Corrector_hasDerivAt_frameBound
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory UnitaryProducts.Corrector
open scoped Topology Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
namespace UnitaryProducts.Prose
theorem _root_.solution :
    Tendsto (fun θ : ℝ ↦ frameBound ((2 * π - θ) / 2)) (𝓝[>] 0)
      (𝓝 (frameBound π)) := by
  have hc := (hasDerivAt_frameBound (x := π)
    (by rw [abs_of_pos pi_pos]; linarith [pi_pos])).continuousAt
  apply hc.tendsto.comp
  have he : (2 * π - (0 : ℝ)) / 2 = π := by ring
  have hw : Tendsto (fun θ : ℝ ↦ 2 * π - θ) (𝓝[>] 0) (𝓝 (2 * π - 0)) :=
    tendsto_const_nhds.sub nhdsWithin_le_nhds
  simpa only [he] using hw.div_const 2
end UnitaryProducts.Prose
