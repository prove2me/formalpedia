-- Prove2me | solution 1 for GlobalTheory.LambdaValuationPowers.chiAvg_eq_sum_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:07:39.540975+00:00
-- url     : https://prove2.me/submissions/987ca167-1ed0-405d-9730-3de0b34d1ca5

import Mathlib
import Definitions.hex_7f.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CoPtMu
import Definitions.hex_27.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SumMulCoPtSbEqSumInv
import Theorems.hex_ee.hex_69.Thm_GlobalTheory_LambdaValuationPowers_sum_mul_coPtSb_eq_sum_inv
import Theorems.hex_ca.hex_09.Thm_GlobalTheory_LambdaValuationPowers_chiAvg_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LambdaValuationPowers
variable {K : Type*} [Field K] [CharZero K]
omit [CharZero K]
namespace GlobalTheory.LambdaValuationPowers
theorem _root_.solution (N p m k : ℕ) [NeZero N] (ψ : DirichletCharacter K (p ^ m)) (χ : DirichletCharacter K N)
    (c d x : ℤ) (s : ℕ) :
    chiAvg N p m k ψ (fun n => χ (n : ZMod N)) c d x s =
      ∑ δ : (ZMod N)ˣ, χ (δ : ZMod N) *
        coPtSb N p m k ψ c d (x * (((δ⁻¹ : (ZMod N)ˣ) : ZMod N).val : ℤ)) (((δ⁻¹ : (ZMod N)ˣ) : ZMod N).val : ℤ) s := by
  have h := chiAvg_inv N p m k ψ χ⁻¹ c d x s
  rw [inv_inv] at h
  rw [h, sum_mul_coPtSb_eq_sum_inv, inv_inv]
end GlobalTheory.LambdaValuationPowers
