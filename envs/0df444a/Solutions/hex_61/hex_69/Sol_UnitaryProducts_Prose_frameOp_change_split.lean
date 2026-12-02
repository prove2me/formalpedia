-- Prove2me | solution 1 for UnitaryProducts.Prose.frameOp_change_split
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:31:38.751026+00:00
-- url     : https://prove2.me/submissions/fe652a19-2363-4b30-9828-3e40537789fc

module
public import Definitions.hex_e3.hex_20.Def_UnitaryProducts_Prose_Introduction
public import Definitions.hex_ea.hex_ea.Def_UnitaryProducts_Evolution_PartitionIndependent
public import Definitions.hex_14.hex_1f.Def_UnitaryProducts_Comparison_SharpInT
public import Definitions.hex_3e.hex_52.Def_UnitaryProducts_Prose_LocalSteps
public import Theorems.hex_0f.hex_d5.Thm_UnitaryProducts_frameOp_sub
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Complex Set MeasureTheory Filter
open UnitaryProducts.Paper UnitaryProducts.Corrector
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Prose
theorem _root_.solution (Ω Ω' D D' : 𝕄) :
    ‖frameOp Ω' D' - frameOp Ω D‖ ≤
      ‖frameOp Ω' (D' - D)‖ +
      ‖(positiveFrameSeries (adL Ω') - positiveFrameSeries (adL Ω)) D‖ := by
  have he : frameOp Ω' D' - frameOp Ω D = frameOp Ω' (D' - D) +
      (positiveFrameSeries (adL Ω') - positiveFrameSeries (adL Ω)) D := by
    rw [frameOp_sub]
    simp only [frameOp, ContinuousLinearMap.sub_apply]
    abel
  rw [he]
  exact norm_add_le _ _
end UnitaryProducts.Prose
