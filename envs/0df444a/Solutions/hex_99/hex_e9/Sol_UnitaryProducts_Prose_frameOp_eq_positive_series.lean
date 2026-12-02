-- Prove2me | solution 1 for UnitaryProducts.Prose.frameOp_eq_positive_series
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:37:26.127441+00:00
-- url     : https://prove2.me/submissions/7e288438-a028-462b-95af-6f091b9e0890

module
public import Mathlib.Algebra.Order.Round
public import Definitions.hex_fc.hex_eb.Def_UnitaryProducts_Comparison_OneSize
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Theorems.hex_a2.hex_d8.Thm_UnitaryProducts_Corrector_summable_norm_positiveFrameSeries
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_bc.hex_06.Thm_UnitaryProducts_tsum_apply_of_summable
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
theorem _root_.solution {d : ℕ} [NeZero d]
    (H D : Matrix (Fin d) (Fin d) ℂ) (hw : ‖adL H‖ < 2 * π) :
    frameOp H D = ∑' n : ℕ, (frameCoeff n : ℂ) • (adL H ^ n) D := by
  unfold frameOp positiveFrameSeries
  have hs := (summable_norm_positiveFrameSeries (adL H) hw).of_norm
  rw [tsum_apply_of_summable hs]
  simp only [ContinuousLinearMap.smul_apply]
end UnitaryProducts.Prose
