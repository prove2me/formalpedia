-- Prove2me | solution 1 for GlobalTheory.T.fischer_pairing_adjoint_lower_block
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:08:45.78172+00:00
-- url     : https://prove2.me/submissions/9798003b-9c7a-4f58-b8ef-47a83ad5e95f

import Mathlib
import Definitions.hex_8b.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerPairingAdjointLowerBlock
import Mathlib
import Definitions.hex_f7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSNeZero
import Definitions.hex_76.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerPairingAdjointLowerBlockStatement
import Theorems.hex_a3.hex_41.Thm_GlobalTheory_CharPair_SecondBlockS_pair_fockAct1_inr_inr_embS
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
theorem solution : ∀ (P Q S : ℕ) (h : Q ≤ S) (k' : ℕ) (b b' : Fin Q) (G : Mdl P Q) (f : Pol P Q 0 S), GlobalTheory.DefLift.BilFischer.pair (fockAct1 P Q 0 S (Eab (Sum.inr b) (Sum.inr b')) f) (embS P Q S h k' G) = GlobalTheory.DefLift.BilFischer.pair f (embS P Q S h k' (opS P Q S k' (Sum.inr b) (Sum.inr b') G)) := by
  first | exact @GlobalTheory.CharPair.SecondBlockS.pair_fockAct1_inr_inr_embS | exact GlobalTheory.CharPair.SecondBlockS.pair_fockAct1_inr_inr_embS | (intros; apply GlobalTheory.CharPair.SecondBlockS.pair_fockAct1_inr_inr_embS <;> assumption)
