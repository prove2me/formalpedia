-- Prove2me | solution 1 for GlobalTheory.T.fischer_pairing_adjoint_mixed_lower
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:08:45.666385+00:00
-- url     : https://prove2.me/submissions/644564f7-29f9-4241-978e-388c71be22a0

import Mathlib
import Definitions.hex_75.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerPairingAdjointMixedLower
import Mathlib
import Definitions.hex_f7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSNeZero
import Definitions.hex_60.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerPairingAdjointMixedLowerStatement
import Theorems.hex_0c.hex_0c.Thm_GlobalTheory_CharPair_fockAct1_Eab_inr_inl_embS_pair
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
theorem solution : ∀ (P Q S : ℕ) (h : Q ≤ S) (k' : ℕ) (a : Fin P) (b : Fin Q) (G : Mdl P Q) (f : Pol P Q 0 S), GlobalTheory.DefLift.BilFischer.pair (fockAct1 P Q 0 S (Eab (Sum.inr b) (Sum.inl a)) f) (embS P Q S h k' G) = GlobalTheory.DefLift.BilFischer.pair f (embS P Q S h k' (opS P Q S k' (Sum.inr b) (Sum.inl a) G)) := by
  first | exact @GlobalTheory.CharPair.fockAct1_Eab_inr_inl_embS_pair | exact GlobalTheory.CharPair.fockAct1_Eab_inr_inl_embS_pair | (intros; apply GlobalTheory.CharPair.fockAct1_Eab_inr_inl_embS_pair <;> assumption)
