-- Prove2me | solution 1 for PeterfalviProblem.eq_one_of_conj_primeLineGenerator_mem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:46:25.066145+00:00
-- url     : https://prove2.me/submissions/fc167b73-4461-4940-923f-13c7879bc33e

import Definitions.hex_2f.hex_45.Def_PeterfalviProblem_Basic_NormOneUnits
import Definitions.hex_0a.hex_e9.Def_PeterfalviProblem_Basic_FrobeniusGroup
import Theorems.hex_04.hex_a8.Thm_PeterfalviProblem_normOneMulAction_apply
attribute [local simp] PeterfalviProblem.normOneMulAction_apply

set_option autoImplicit false
open PeterfalviProblem
variable (p q : ℕ) [Fact p.Prime]
namespace PeterfalviProblem
theorem _root_.solution (u : normOneUnits p q)
    (h : primeLineGenerator p q * SemidirectProduct.inr u * (primeLineGenerator p q)⁻¹ ∈
      normOneFrobeniusComplement p q) : u = 1 := by
  obtain ⟨v, hv⟩ := h
  have hleft := congrArg (fun g : normOneFrobeniusGroup p q => g.left.toAdd) hv
  simp only [primeLineGenerator, SemidirectProduct.left_inr, toAdd_one, ← map_inv,
    SemidirectProduct.mul_left, SemidirectProduct.mul_right, SemidirectProduct.left_inl,
    SemidirectProduct.right_inr, SemidirectProduct.right_inl, one_mul, map_one, mul_one,
    toAdd_mul, toAdd_ofAdd, ← ofAdd_neg, normOneMulAction_apply] at hleft
  refine Subtype.ext (Units.ext ?_)
  simp only [OneMemClass.coe_one, Units.val_one]
  linear_combination hleft
end PeterfalviProblem
