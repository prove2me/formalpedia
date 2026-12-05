-- Prove2me | solution 1 for GlobalTheory.T.fock_action_lower_left_commutes_embedding
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:11:08.900822+00:00
-- url     : https://prove2.me/submissions/5102800b-8d3a-4263-bd9a-4504576e8b09

import Mathlib
import Definitions.hex_ce.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionLowerLeftCommutesEmbedding
import Mathlib
import Definitions.hex_f7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSNeZero
import Definitions.hex_54.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionLowerLeftCommutesEmbeddingStatement
import Theorems.hex_7e.hex_8d.Thm_GlobalTheory_CharPair_fockAct1_embR_inr_inl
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
theorem solution : ∀ (P Q R : ℕ) (h : P ≤ R) (k : ℕ) (a : Fin P) (b : Fin Q) (G : Mdl P Q), fockAct1 P Q R 0 (Eab (Sum.inr b) (Sum.inl a)) (embR P Q R h k G) = embR P Q R h k (opR P Q R k (Sum.inr b) (Sum.inl a) G) := by
  first | exact @GlobalTheory.CharPair.fockAct1_embR_inr_inl | exact GlobalTheory.CharPair.fockAct1_embR_inr_inl | (intros; apply GlobalTheory.CharPair.fockAct1_embR_inr_inl <;> assumption)
