-- Prove2me | solution 1 for GlobalTheory.Nef.functionFieldPlaceOrder_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T02:59:40.832057+00:00
-- url     : https://prove2.me/submissions/5c9d679f-a608-4f24-97e4-38d923ee8e6a

import Mathlib
import Definitions.hex_d3.hex_85.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_f6.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldZerosFiniteSumOrderEqFinrankStatement
import Definitions.hex_f6.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FunctionFieldFiniteSupportSumOrderEqZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped IntermediateField Polynomial RatFunc
open GlobalTheory.Nef
open GlobalTheory GlobalTheory.Nef
namespace GlobalTheory.Nef
theorem _root_.solution {k F : Type} [Field k] [Field F] [Algebra k F] (v : Place k F) (x : F) (hx : x ≠ 0) :
    ord v x⁻¹ = - ord v x := by
  have h0 : v.1 x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  unfold ord
  rw [map_inv₀, WithZero.log_inv, neg_neg]
end GlobalTheory.Nef
