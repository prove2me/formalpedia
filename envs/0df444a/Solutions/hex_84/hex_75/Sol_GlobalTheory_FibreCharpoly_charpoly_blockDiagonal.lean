-- Prove2me | solution 1 for GlobalTheory.FibreCharpoly.charpoly_blockDiagonal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:51:31.386135+00:00
-- url     : https://prove2.me/submissions/dccf32fd-b45a-4ce5-bd86-a34bade20d4c

import Mathlib
import Definitions.hex_82.hex_40.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TensorProductAction
import Definitions.hex_9c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharmatrixBlockDiagonal
import Theorems.hex_6f.hex_8f.Thm_GlobalTheory_FibreCharpoly_charmatrix_blockDiagonal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.FibreCharpoly
namespace GlobalTheory.FibreCharpoly
theorem _root_.solution {m o R : Type} [Fintype m] [DecidableEq m] [Fintype o]
    [DecidableEq o] [CommRing R] (B : o → Matrix m m R) :
    (Matrix.blockDiagonal B).charpoly = ∏ k, (B k).charpoly := by
  rw [Matrix.charpoly, charmatrix_blockDiagonal, Matrix.det_blockDiagonal]
  rfl
end GlobalTheory.FibreCharpoly
