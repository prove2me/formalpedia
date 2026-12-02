-- Prove2me | solution 1 for UnitaryProducts.PaperProof.centered_endpoint_average_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:16:13.396322+00:00
-- url     : https://prove2.me/submissions/00470690-4608-42fc-999f-006dcc243f70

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
public import Theorems.hex_d5.hex_0e.Thm_UnitaryProducts_Paper_norm_le_unitSupNorm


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
theorem _root_.solution (Hd : ℝ → 𝕄)
    (hc : ContinuousOn Hd (Icc (0 : ℝ) 1)) (b : ℝ)
    (hb : unitSupNorm (fun s ↦ Hd s - b • (1 : 𝕄)) = unitCenteredNorm Hd) :
    (‖Hd 0 - b • (1 : 𝕄)‖ + ‖Hd 1 - b • (1 : 𝕄)‖) / 2 ≤ unitCenteredNorm Hd := by
  have hzero := (norm_le_unitSupNorm (hc.sub continuousOn_const)
    (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)).trans_eq hb
  have hone := (norm_le_unitSupNorm (hc.sub continuousOn_const)
    (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)).trans_eq hb
  change ‖Hd 0 - b • (1 : 𝕄)‖ ≤ unitCenteredNorm Hd at hzero
  change ‖Hd 1 - b • (1 : 𝕄)‖ ≤ unitCenteredNorm Hd at hone
  linarith
end UnitaryProducts.PaperProof
