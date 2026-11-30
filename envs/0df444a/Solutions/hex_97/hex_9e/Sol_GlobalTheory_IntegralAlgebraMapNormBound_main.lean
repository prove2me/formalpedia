-- Prove2me | solution 1 for GlobalTheory.IntegralAlgebraMapNormBound.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T01:10:47.791614+00:00
-- url     : https://prove2.me/submissions/6b1aabf6-6e71-4340-ba5b-0760ec45f923

import Mathlib
import Definitions.hex_a0.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormAlgebraMapLeOne
import Theorems.hex_e4.hex_85.Thm_GlobalTheory_IntegralAlgebraMapNormBound_norm_le_one_of_isIntegral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IntegralAlgebraMapNormBound
open Polynomial
namespace GlobalTheory.IntegralAlgebraMapNormBound
theorem _root_.solution : ∀ {l : ℕ} [inst : Fact (Nat.Prime l)] (x : PadicAlgCl l),
    IsIntegral ℤ_[l] x → ‖x‖ ≤ (1 : ℝ) :=
  fun x hx => norm_le_one_of_isIntegral x hx
end GlobalTheory.IntegralAlgebraMapNormBound
