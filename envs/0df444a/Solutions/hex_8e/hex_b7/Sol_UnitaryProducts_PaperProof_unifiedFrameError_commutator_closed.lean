-- Prove2me | solution 1 for UnitaryProducts.PaperProof.unifiedFrameError_commutator_closed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:02:14.685534+00:00
-- url     : https://prove2.me/submissions/820ac185-d049-44f8-9032-32178441a99f

module
public import Definitions.hex_bf.hex_0a.Def_UnitaryProducts_PaperProof_GeneralSeries
public import Definitions.hex_e1.hex_1c.Def_UnitaryProducts_Corrector_PartialFractions
public import Definitions.hex_72.hex_ad.Def_UnitaryProducts_PaperProof_CommutatorTelescope
public import Theorems.hex_25.hex_62.Thm_UnitaryProducts_PaperProof_unifiedFrameError_commutator_series
public import Theorems.hex_9e.hex_3d.Thm_UnitaryProducts_PaperProof_summable_frameOp_positive
public import Theorems.hex_e9.hex_e4.Thm_UnitaryProducts_PaperProof_frameOp_sub_zero_series
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped Matrix.Norms.L2Operator Topology BigOperators
open Complex Real Set Filter MeasureTheory
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper.UnitStepsProse
open UnitaryProducts UnitaryProducts.PaperProof
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution [NeZero d] (Ω B D : 𝕄)
    (ha : ‖I • adL Ω‖ < 2 * π) :
    unifiedFrameError Ω (adL Ω B) D =
      (frameOp Ω (adL B D) - (frameBound 0 : ℂ) • adL B D) -
        adL B (frameOp Ω D - (frameBound 0 : ℂ) • D) := by
  have hs (E : 𝕄) : Summable (fun n : ℕ ↦
      ((frameCoeff (n + 1) : ℝ) : ℂ) • (adL Ω ^ (n + 1)) E) := by
    simpa only [Nat.add_assoc] using
      (summable_nat_add_iff 1).mpr (summable_frameOp_positive Ω E ha)
  rw [unifiedFrameError_commutator_series Ω B D ha,
    frameOp_sub_zero_series Ω (adL B D) ha, frameOp_sub_zero_series Ω D ha,
    (adL B).map_tsum (hs D), ← (hs (adL B D)).tsum_sub ((adL B).summable (hs D))]
  apply tsum_congr
  intro n
  simp only [smul_sub, map_smul]
end UnitaryProducts.PaperProof
