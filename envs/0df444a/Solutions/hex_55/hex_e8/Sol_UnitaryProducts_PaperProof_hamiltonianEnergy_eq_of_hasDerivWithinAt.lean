-- Prove2me | solution 1 for UnitaryProducts.PaperProof.hamiltonianEnergy_eq_of_hasDerivWithinAt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:36:27.028263+00:00
-- url     : https://prove2.me/submissions/540e4fa9-8eeb-4433-93fb-9429555dd2b9

module
public import Definitions.hex_6b.hex_d6.Def_UnitaryProducts_Paper_Vocabulary
public import Definitions.hex_71.hex_d8.Def_UnitaryProducts_PaperProof_PropTransfer
public import Definitions.hex_ec.hex_e5.Def_UnitaryProducts_PaperProof_UnitRounded
public import Definitions.hex_a6.hex_b8.Def_UnitaryProducts_PaperProof_UniformComparison
public import Definitions.hex_89.hex_0e.Def_UnitaryProducts_PaperProof_UniformTruncation
public import Definitions.hex_82.hex_fc.Def_UnitaryProducts_PaperProof_UniformConstants
public import Definitions.hex_69.hex_b7.Def_UnitaryProducts_PaperProof_CenteredUnitSteps
public import Definitions.hex_51.hex_d0.Def_UnitaryProducts_PaperProof_FrameUnitSteps
public import Definitions.hex_61.hex_d2.Def_UnitaryProducts_PaperProof_PropJumps
public import Definitions.hex_07.hex_32.Def_UnitaryProducts_PaperProof_CanonicalCell
public import Definitions.hex_3a.hex_f6.Def_UnitaryProducts_Prose_ChainSteps
public import Definitions.hex_ae.hex_f5.Def_UnitaryProducts_PaperProof_ClosedCellCorrector
public import Definitions.hex_bc.hex_3c.Def_UnitaryProducts_PaperProof_UniformConsequences
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Complex Set Real MeasureTheory Matrix Filter
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
noncomputable section
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.PaperProof
theorem _root_.solution (w L : ℝ) (H Hd : ℝ → 𝕄)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s) :
    hamiltonianEnergy w L H = cellConstant w * (‖Hd 0‖ + ‖Hd 1‖) +
      (1 / 24 + frameMult w) * L +
      (cellConstant w / 4 + 1 / 64 + 2 * deriv frameMult w) * unitSupNorm Hd ^ 2 := by
  have heq : EqOn (derivWithin H (Icc (0 : ℝ) 1)) Hd (Icc (0 : ℝ) 1) :=
    fun s hs ↦ (hd s hs).derivWithin (uniqueDiffOn_Icc_zero_one s hs)
  have hsup : unitSupNorm (derivWithin H (Icc (0 : ℝ) 1)) = unitSupNorm Hd := by
    unfold unitSupNorm
    congr 1
    exact Set.image_congr fun s hs ↦ congrArg norm (heq hs)
  simp only [hamiltonianEnergy, heq (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num),
    heq (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num), hsup]
end UnitaryProducts.PaperProof
