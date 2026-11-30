-- Prove2me | solution 1 for GlobalTheory.LambdaValuationPowers.sum_mul_coPtSb_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:04:09.00808+00:00
-- url     : https://prove2.me/submissions/e41f5ebc-46ed-439e-93f7-cc4edd216826

import Mathlib
import Definitions.hex_7f.hex_26.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CoPtMu
import Definitions.hex_27.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SumMulCoPtSbEqSumInv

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
    ∑ δ : (ZMod N)ˣ, χ (δ : ZMod N) * coPtSb N p m k ψ c d (((t : ZMod N).val : ℤ) * (x * ((δ : ZMod N).val : ℤ)))
        (((t : ZMod N).val : ℤ) * ((δ : ZMod N).val : ℤ)) s =
      (χ (t : ZMod N))⁻¹ *
        ∑ δ : (ZMod N)ˣ, χ (δ : ZMod N) * coPtSb N p m k ψ c d (x * ((δ : ZMod N).val : ℤ)) ((δ : ZMod N).val : ℤ) s := by
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft t) _ _ fun δ => ?_
  have hb : ((t : ZMod N).val : ℤ) * ((δ : ZMod N).val : ℤ) ≡ (((t * δ : (ZMod N)ˣ) : ZMod N).val : ℤ) [ZMOD N] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    simp only [ZMod.natCast_zmod_val]
  have ha : ((t : ZMod N).val : ℤ) * (x * ((δ : ZMod N).val : ℤ)) ≡ x * (((t * δ : (ZMod N)ˣ) : ZMod N).val : ℤ) [ZMOD N] := by
    rw [mul_left_comm]
    exact hb.mul_left x
  have ht : χ (t : ZMod N) ≠ 0 := by
    rw [← MulChar.coe_toUnitHom]
    exact Units.ne_zero _
  rw [coPtSb_congr N p m k ψ c d ha hb]
  simp only [Equiv.coe_mulLeft, Units.val_mul, map_mul]
  field_simp
end GlobalTheory.LambdaValuationPowers
