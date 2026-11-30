-- Prove2me | solution 1 for GlobalTheory.LambdaValuationPowers.chiAvg_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:07:41.389725+00:00
-- url     : https://prove2.me/submissions/a2cb579b-a29f-4242-8a08-206bf6253d69

import Mathlib
import Definitions.hex_7f.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CoPtMu
import Definitions.hex_27.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SumMulCoPtSbEqSumInv
import Theorems.hex_58.hex_1b.Thm_GlobalTheory_LambdaValuationPowers_sum_mul_coPtSb_shift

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
    (c d x : ℤ) (t : (ZMod N)ˣ) (s : ℕ) :
    ∑ δ : (ZMod N)ˣ, (χ (δ : ZMod N))⁻¹ * coPtSb N p m k ψ c d (((t : ZMod N).val : ℤ) * (x * ((δ : ZMod N).val : ℤ)))
        (((t : ZMod N).val : ℤ) * ((δ : ZMod N).val : ℤ)) s =
      χ (t : ZMod N) * chiAvg N p m k ψ (fun n => χ (n : ZMod N)) c d x s := by
  have h := sum_mul_coPtSb_shift N p m k ψ χ⁻¹ c d x t s
  simp only [MulChar.inv_apply_eq_inv', inv_inv] at h
  simp only [h, chiAvg, ZMod.natCast_zmod_val]
end GlobalTheory.LambdaValuationPowers
