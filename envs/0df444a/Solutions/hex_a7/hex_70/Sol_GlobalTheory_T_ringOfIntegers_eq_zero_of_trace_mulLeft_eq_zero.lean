-- Prove2me | solution 1 for GlobalTheory.T.ringOfIntegers_eq_zero_of_trace_mulLeft_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T01:43:25.963133+00:00
-- url     : https://prove2.me/submissions/49ac9f83-c86d-40c4-9a31-d621eb3cb298

import Mathlib
import Definitions.hex_69.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingOfIntegersTraceMulLeftNondegenerate
import Mathlib
import Definitions.hex_b8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingOfIntegersTraceMulLeftNondegenerateStatement
import Theorems.hex_fa.hex_23.Thm_GlobalTheory_ringOfIntegers_trace_mulLeft_nondegenerate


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (x : 𝓞 K), (∀ y : 𝓞 K, LinearMap.trace ℤ (𝓞 K) (LinearMap.mulLeft ℤ (x * y)) = 0) → x = 0 := by
  first | (exact @GlobalTheory.ringOfIntegers_trace_mulLeft_nondegenerate) | (exact GlobalTheory.ringOfIntegers_trace_mulLeft_nondegenerate) | (intros; apply GlobalTheory.ringOfIntegers_trace_mulLeft_nondegenerate  <;> assumption)
end _root_.GlobalTheory.T
