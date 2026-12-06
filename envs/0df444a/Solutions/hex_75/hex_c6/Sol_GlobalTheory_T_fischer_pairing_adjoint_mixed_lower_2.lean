-- Prove2me | solution 2 for GlobalTheory.T.fischer_pairing_adjoint_mixed_lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T22:22:08.145401+00:00
-- url     : https://prove2.me/submissions/78908746-3313-46c2-a9d5-b1a2f16dca6a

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
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (P Q S : ℕ) (h : Q ≤ S) (k' : ℕ) (a : Fin P) (b : Fin Q) (G : Mdl P Q) (f : Pol P Q 0 S), GlobalTheory.DefLift.BilFischer.pair (fockAct1 P Q 0 S (Eab (Sum.inr b) (Sum.inl a)) f) (embS P Q S h k' G) = GlobalTheory.DefLift.BilFischer.pair f (embS P Q S h k' (opS P Q S k' (Sum.inr b) (Sum.inl a) G)) := by
  first | exact @GlobalTheory.CharPair.fockAct1_Eab_inr_inl_embS_pair | exact GlobalTheory.CharPair.fockAct1_Eab_inr_inl_embS_pair | (intros; apply GlobalTheory.CharPair.fockAct1_Eab_inr_inl_embS_pair <;> assumption)
end _root_.GlobalTheory.T
