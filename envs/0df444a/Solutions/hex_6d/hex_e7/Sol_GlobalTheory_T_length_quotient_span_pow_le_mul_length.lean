-- Prove2me | solution 1 for GlobalTheory.T.length_quotient_span_pow_le_mul_length
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:39:41.245777+00:00
-- url     : https://prove2.me/submissions/26446c24-b78c-4546-b02f-49389f4f4f33

import Mathlib
import Definitions.hex_6f.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LengthQuotientSpanPowLeMulLength
import Mathlib
import Definitions.hex_0e.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LengthQuotientSpanPowLeMulLengthStatement
import Theorems.hex_c1.hex_98.Thm_GlobalTheory_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Pointwise
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (O : Type) [CommRing O] (p : O) (n : ℕ), Module.length O (O ⧸ Ideal.span {p ^ n}) ≤ (n : ℕ∞) * Module.length O (O ⧸ Ideal.span {p}) := by
  first | exact @GlobalTheory.main | exact GlobalTheory.main | (intros; apply GlobalTheory.main <;> assumption)
end _root_.GlobalTheory.T
