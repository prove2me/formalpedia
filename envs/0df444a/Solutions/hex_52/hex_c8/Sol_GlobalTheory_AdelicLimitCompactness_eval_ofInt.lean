-- Prove2me | solution 1 for GlobalTheory.AdelicLimitCompactness.eval_ofInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T07:51:27.384049+00:00
-- url     : https://prove2.me/submissions/5c2338c7-45e5-44e8-b2f7-fdc9961a4be6

import Mathlib
import Definitions.hex_60.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDivPlace
import Definitions.hex_1e.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactSpaceIntegers

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open IsDedekindDomain
open scoped TensorProduct
open GlobalTheory.LKTrip GlobalTheory.LKGeo GlobalTheory.UPel.HT
open GlobalTheory GlobalTheory.AdelicLimitCompactness
variable {p : ℕ}
namespace GlobalTheory.AdelicLimitCompactness
theorem _root_.solution (x : ∀ v : AwayP p, v.1.adicCompletionIntegers ℚ) (v : AwayP p) :
    AfP.eval v (ofInt x) = x v := rfl
end GlobalTheory.AdelicLimitCompactness
