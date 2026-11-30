-- Prove2me | solution 1 for GlobalTheory.T.quotient_flat_of_completion_flat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:20:53.918073+00:00
-- url     : https://prove2.me/submissions/e1d49efe-55cd-40e4-9a1a-8b7aeae70301

import Mathlib
import Definitions.hex_88.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientFlatOfCompletionFlat
import Mathlib
import Definitions.hex_f7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientFlatOfCompletionFlatStatement
import Theorems.hex_ba.hex_12.Thm_GlobalTheory_flat_quot_of_flat_adicCompletion


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A : Type) [CommRing A] (f : A) (M : Type) [AddCommGroup M] [Module A M],
  Module.Flat (AdicCompletion (Ideal.span {f}) A) (TensorProduct A (AdicCompletion (Ideal.span {f}) A) M) →
  Module.Flat (A ⧸ Ideal.span {f}) (TensorProduct A (A ⧸ Ideal.span {f}) M) := by
  first | exact @GlobalTheory.flat_quot_of_flat_adicCompletion | exact GlobalTheory.flat_quot_of_flat_adicCompletion | (intros; apply GlobalTheory.flat_quot_of_flat_adicCompletion <;> assumption)
end _root_.GlobalTheory.T
