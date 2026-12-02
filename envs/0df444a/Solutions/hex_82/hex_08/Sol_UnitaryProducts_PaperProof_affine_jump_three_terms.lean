-- Prove2me | solution 1 for UnitaryProducts.PaperProof.affine_jump_three_terms
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:15:34.097482+00:00
-- url     : https://prove2.me/submissions/b325d650-90a5-4ed0-85c9-1d1dcfbe10dd

module
public import Definitions.hex_44.hex_06.Def_UnitaryProducts_PaperProof_UnifiedJumpsSupport
public import Definitions.hex_4d.hex_bf.Def_UnitaryProducts_PaperProof_AffineJumps
public import Theorems.hex_0f.hex_d5.Thm_UnitaryProducts_frameOp_sub


set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open Real Complex Set Filter MeasureTheory
open scoped Topology BigOperators Matrix.Norms.L2Operator
open UnitaryProducts UnitaryProducts.Corrector UnitaryProducts.Paper
open UnitaryProducts UnitaryProducts.PaperProof
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
local notation "J" => Icc (0 : ℝ) 1
set_option maxHeartbeats 800000
namespace UnitaryProducts.PaperProof
theorem _root_.solution (A B Da Db Ea Eb : 𝕄) :
    frameOp B Db - frameOp A Da =
      frameOp B (Db - Eb) + (frameOp B Eb - frameOp A Ea) + frameOp A (Ea - Da) := by
  rw [frameOp_sub, frameOp_sub]
  abel
end UnitaryProducts.PaperProof
