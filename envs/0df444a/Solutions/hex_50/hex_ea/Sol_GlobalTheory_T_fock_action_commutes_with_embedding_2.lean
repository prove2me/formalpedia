-- Prove2me | solution 2 for GlobalTheory.T.fock_action_commutes_with_embedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T22:22:49.393413+00:00
-- url     : https://prove2.me/submissions/aba01fe3-dc52-4d34-8374-bfc62c8c6e46

import Mathlib
import Definitions.hex_9b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionCommutesWithEmbedding
import Mathlib
import Definitions.hex_f7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSNeZero
import Definitions.hex_7c.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionCommutesWithEmbeddingStatement
import Theorems.hex_d4.hex_f3.Thm_GlobalTheory_CharPair_fockAct1_Eab_inl_inr_embR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CharPair
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (P Q R : ℕ) (h : P ≤ R) (k : ℕ) (a : Fin P) (b : Fin Q) (G : Mdl P Q), fockAct1 P Q R 0 (Eab (Sum.inl a) (Sum.inr b)) (embR P Q R h k G) = embR P Q R h k (opR P Q R k (Sum.inl a) (Sum.inr b) G) := by
  first | exact @GlobalTheory.CharPair.fockAct1_Eab_inl_inr_embR | exact GlobalTheory.CharPair.fockAct1_Eab_inl_inr_embR | (intros; apply GlobalTheory.CharPair.fockAct1_Eab_inl_inr_embR <;> assumption)
end _root_.GlobalTheory.T
