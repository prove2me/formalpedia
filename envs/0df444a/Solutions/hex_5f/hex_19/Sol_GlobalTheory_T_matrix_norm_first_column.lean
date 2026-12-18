-- Prove2me | solution 1 for GlobalTheory.T.matrix_norm_first_column
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-17T23:22:06.515481+00:00
-- url     : https://prove2.me/submissions/978e9705-92f7-415c-a9cd-9c42d67df738

import Mathlib
import Definitions.hex_ec.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixNormFirstColumn
import Mathlib
import Definitions.hex_6b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTriSelf
import Definitions.hex_cc.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixNormFirstColumnStatement
import Theorems.hex_5a.hex_42.Thm_P2M_GlobalTheory_TriFrame_matNorm_zero_eq_sup__bf34dd91d6df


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
theorem _root_.solution : ∀ {C : Type} [NontriviallyNormedField C] {r : ℕ} (N : Matrix (Fin (r+1)) (Fin (r+1)) C), matNorm N 0 = Finset.univ.sup' Finset.univ_nonempty (fun l => ‖N l 0‖) := by
  first | exact @GlobalTheory.TriFrame.matNorm_zero_eq_sup' | exact GlobalTheory.TriFrame.matNorm_zero_eq_sup' | (intros; apply GlobalTheory.TriFrame.matNorm_zero_eq_sup' <;> assumption)
end _root_.GlobalTheory.T
