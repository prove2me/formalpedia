-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.eq_of_valuationPoint_pow_eq_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:31:56.700984+00:00
-- url     : https://prove2.me/submissions/d91df0ea-ee45-48cf-9a39-eaaf3f7d2415

import Mathlib
import Definitions.hex_87.hex_b4.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyPoints
import Definitions.hex_07.hex_38.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyValuation
import Theorems.hex_fb.hex_5f.Thm_GroundTheory_Arith_Abelian_exists_valuationPoint_eq_exp_neg_one
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some



set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
  IsDedekindDomain WithZero IntermediateField
open scoped nonZeroDivisors
universe u
variable {F : Type u} [Field F]
variable {W : WeierstrassCurve F} [IsAlgClosed F] [W.IsElliptic]
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (P : W.toAffine.Point) {e e' : ℕ}
    (h : ∀ f, valuationPoint W P f ^ e = valuationPoint W P f ^ e') : e = e' := by
  obtain ⟨t, ht⟩ := exists_valuationPoint_eq_exp_neg_one W P
  have := h t
  rw [ht, ← exp_nsmul, ← exp_nsmul, exp_inj] at this
  simp only [nsmul_eq_mul, mul_neg, mul_one, neg_inj] at this
  exact_mod_cast this
end GroundTheory.Arith.Abelian
