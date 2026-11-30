-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.Isogeny.exists_comap_eq_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T09:07:43.096146+00:00
-- url     : https://prove2.me/submissions/98df814a-e181-4c81-a245-80c6b24b19b6

import Mathlib
import Definitions.hex_87.hex_b4.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyPoints
import Definitions.hex_6e.hex_cb.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenySeparable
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
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IntermediateField
universe u
variable {F : Type u} [Field F] [IsAlgClosed F] [DecidableEq F] {E E' : WeierstrassCurve F}
  [E.IsElliptic] [E'.IsElliptic]
open GroundTheory.Arith.Abelian.Isogeny
namespace GroundTheory.Arith.Abelian.Isogeny
theorem _root_.solution (φ : Isogeny E E') {a : E.toAffine.FunctionField} (ha : a ∈ φ.fixedKer) :
    ∃ f : E'.toAffine.FunctionField, φ.comap f = a ^ φ.insepDeg := by
  have := φ.finiteDimensional
  set x : φ.fixedKer := ⟨a, ha⟩
  obtain ⟨n, y, hmin⟩ := IsPurelyInseparable.minpoly_eq_X_pow_sub_C φ.comap.fieldRange
    (ringExpChar φ.comap.fieldRange) x
  have hint : IsIntegral φ.comap.fieldRange x := Algebra.IsIntegral.isIntegral x
  have hdvd := minpoly.degree_dvd hint
  rw [hmin, natDegree_sub_C, natDegree_X_pow] at hdvd
  obtain ⟨c, hc⟩ := hdvd
  have hroot := minpoly.aeval φ.comap.fieldRange x
  rw [hmin, map_sub, map_pow, aeval_X, aeval_C, sub_eq_zero] at hroot
  obtain ⟨f, hf⟩ := (y ^ c).2
  refine ⟨f, ?_⟩
  have : x ^ φ.insepDeg = algebraMap φ.comap.fieldRange φ.fixedKer (y ^ c) := by
    rw [insepDeg, hc, pow_mul, hroot, map_pow]
  have := congrArg (fun z : φ.fixedKer => (z : E.toAffine.FunctionField)) this
  simp only [SubmonoidClass.coe_pow] at this
  have hf' : φ.comap f = ((y ^ c : φ.comap.fieldRange) : E.toAffine.FunctionField) := hf
  rw [hf']
  exact this.symm
end GroundTheory.Arith.Abelian.Isogeny
