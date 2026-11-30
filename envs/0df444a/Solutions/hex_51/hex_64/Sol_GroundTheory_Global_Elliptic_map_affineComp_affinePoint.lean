-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.map_affineComp_affinePoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:05:39.558962+00:00
-- url     : https://prove2.me/submissions/3b78c0df-7d1b-4211-8cfa-82d9a7c0a4fa

import Mathlib
import Definitions.hex_e0.hex_0d.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicGerm
import Definitions.hex_71.hex_5e.Def_GroundTheory_GlobalFields_ComplexMultiplication_UniformizationGroup
import Definitions.hex_bd.hex_98.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogeny
import Definitions.hex_d9.hex_bb.Def_GroundTheory_GlobalFields_ComplexMultiplication_AnalyticAlgebraicPoints
import Theorems.hex_8d.hex_f8.Thm_GroundTheory_Arith_Abelian_xOf_neg
import Theorems.hex_d2.hex_84.Thm_GroundTheory_Arith_Abelian_xOf_some
import Theorems.hex_73.hex_18.Thm_GroundTheory_Global_Elliptic_affineComp_germ
import Theorems.hex_e9.hex_bd.Thm_GroundTheory_Global_Elliptic_torusEquivPoint_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.Abelian.xOf_neg
attribute [local simp] GroundTheory.Arith.Abelian.xOf_some
attribute [local simp] GroundTheory.Global.Elliptic.torusEquivPoint_mk



set_option autoImplicit false
open Filter Topology Set Polynomial WeierstrassCurve.Affine GroundTheory.Arith.Abelian
open scoped PeriodPair
noncomputable section
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
variable (L : PeriodPair)
namespace GroundTheory.Global.Elliptic
theorem _root_.solution (t s t' s' : ℂ) (ht : t ≠ 0) (ht' : t' ≠ 0) :
    Point.map (affineComp t' s' ht') (affinePoint L t s ht) =
      affinePoint L (t * t') (t * s' + s) (mul_ne_zero ht ht') := by
  simp only [affinePoint, Point.map_some, Point.some.injEq]
  rw [affineComp_germ t' s' ht' (meromorphic_weierstrassP_affine L t s),
    affineComp_germ t' s' ht' (meromorphic_derivWeierstrassP_half_affine L t s)]
  have e : ∀ z : ℂ, t * (t' * z + s') + s = t * t' * z + (t * s' + s) := fun z ↦ by ring
  simp only [e, and_self]
end GroundTheory.Global.Elliptic
