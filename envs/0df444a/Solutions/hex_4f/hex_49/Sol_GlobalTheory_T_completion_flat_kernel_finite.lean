-- Prove2me | solution 1 for GlobalTheory.T.completion_flat_kernel_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:29:22.114282+00:00
-- url     : https://prove2.me/submissions/f1252711-ddec-4fcd-8bd4-d6bdb3420641

import Mathlib
import Definitions.hex_ea.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletionFlatKernelFinite
import Mathlib
import Definitions.hex_73.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletionFlatKernelFiniteStatement
import Theorems.hex_b2.hex_5d.Thm_GlobalTheory_adicCompletion_tensor_ker_finite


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
  Module.Flat A M →
  Module.Projective (AdicCompletion (Ideal.span {f}) A) (TensorProduct A (AdicCompletion (Ideal.span {f}) A) M) →
  ∀ (n : ℕ) (π : (Fin n → A) →ₗ[A] M), Function.Surjective π →
  Module.Finite (AdicCompletion (Ideal.span {f}) A) (TensorProduct A (AdicCompletion (Ideal.span {f}) A) (LinearMap.ker π)) := by
  first | exact @GlobalTheory.adicCompletion_tensor_ker_finite | exact GlobalTheory.adicCompletion_tensor_ker_finite | (intros; apply GlobalTheory.adicCompletion_tensor_ker_finite <;> assumption)
end _root_.GlobalTheory.T
