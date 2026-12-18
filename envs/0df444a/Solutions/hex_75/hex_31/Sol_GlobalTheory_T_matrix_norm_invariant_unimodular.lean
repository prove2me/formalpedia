-- Prove2me | solution 1 for GlobalTheory.T.matrix_norm_invariant_unimodular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-17T23:55:28.425663+00:00
-- url     : https://prove2.me/submissions/69048df3-635b-4f2d-bb94-cbffb2022a61

import Mathlib
import Definitions.hex_46.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixNormInvariantUnimodular
import Mathlib
import Definitions.hex_6b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTriSelf
import Definitions.hex_7b.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixNormInvariantUnimodularStatement
import Theorems.hex_e0.hex_42.Thm_GlobalTheory_TriFrame_gl_invariant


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
theorem _root_.solution : ∀ {C : Type} [NormedField C] [IsUltrametricDist C] {r : ℕ} (Q Q' N : Matrix (Fin r) (Fin r) C), Q' * Q = 1 → (∀ l k, ‖Q l k‖ ≤ 1) → (∀ l k, ‖Q' l k‖ ≤ 1) → ∀ i, matNorm (Q * N) i = matNorm N i := by
  first | exact @GlobalTheory.TriFrame.gl_invariant | exact GlobalTheory.TriFrame.gl_invariant | (intros; apply GlobalTheory.TriFrame.gl_invariant <;> assumption)
end _root_.GlobalTheory.T
