-- Prove2me | solution 1 for GlobalTheory.T.matrix_norm_block_reduction
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-17T22:51:19.633408+00:00
-- url     : https://prove2.me/submissions/d89a7502-72e0-4a2e-bad8-ef3d6c40a1d3

import Mathlib
import Definitions.hex_e1.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixNormBlockReduction
import Mathlib
import Definitions.hex_6b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTriSelf
import Definitions.hex_db.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixNormBlockReductionStatement
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_2d.hex_42.Thm_GlobalTheory_TriFrame_matNorm_succ_of_blockTri
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.TriFrame
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {C : Type} [NormedField C] {r : ℕ} (N : Matrix (Fin (r+1)) (Fin (r+1)) C), N 0 0 ≠ 0 → (∀ l : Fin r, N l.succ 0 = 0) → ∀ i : Fin r, matNorm N i.succ = matNorm (N.submatrix Fin.succ Fin.succ) i := by
  first | exact @GlobalTheory.TriFrame.matNorm_succ_of_blockTri | exact GlobalTheory.TriFrame.matNorm_succ_of_blockTri | (intros; apply GlobalTheory.TriFrame.matNorm_succ_of_blockTri <;> assumption)
end _root_.GlobalTheory.T
