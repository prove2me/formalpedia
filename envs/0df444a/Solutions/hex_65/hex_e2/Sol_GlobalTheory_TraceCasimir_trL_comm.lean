-- Prove2me | solution 1 for GlobalTheory.TraceCasimir.trL_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:24:56.545087+00:00
-- url     : https://prove2.me/submissions/f212eaeb-1c09-431b-8d5d-d17b49e45c5e

import Mathlib
import Definitions.hex_85.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSeparabilityElementOfTraceNondegenerate
import Theorems.hex_e1.hex_10.Thm_GlobalTheory_TraceCasimir_trL_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.TraceCasimir
variable {A : Type} [Ring A] [Module.Free ℤ A] [Module.Finite ℤ A]
namespace GlobalTheory.TraceCasimir
theorem _root_.solution (x y : A) : trL (x * y) = trL (y * x) := by
  rw [trL_apply, trL_apply, LinearMap.mulLeft_mul, LinearMap.mulLeft_mul]
  exact LinearMap.trace_mul_comm ℤ _ _
end GlobalTheory.TraceCasimir
