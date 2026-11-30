-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.divisorEquiv_canonicalDivisor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:32:45.281137+00:00
-- url     : https://prove2.me/submissions/d5ea431c-c7e4-44cf-9cfc-1f24bbdb9774

import Mathlib
import Definitions.hex_9d.hex_c3.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveDivisors
import Definitions.hex_fb.hex_75.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveProper
import Definitions.hex_57.hex_97.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorTensor
import Definitions.hex_05.hex_82.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorInvertible
import Definitions.hex_d8.hex_bb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorPicard
import Definitions.hex_8e.hex_c1.Def_GroundTheory_FunctionField_DivisorDegree
import Definitions.hex_c8.hex_01.Def_GroundTheory_FunctionField_WeilDifferential
import Definitions.hex_27.hex_e4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveCanonical
import Theorems.hex_e0.hex_ef.Thm_GroundTheory_Arith_SchemeCoh_divisorEquiv_apply_toPlace
import Theorems.hex_6a.hex_05.Thm_GroundTheory_Arith_SchemeCoh_placeEquiv_apply
import Theorems.hex_61.hex_3c.Thm_GroundTheory_FunctionField_Pic_deg_mk
import Theorems.hex_20.hex_85.Thm_GroundTheory_FunctionField_Place_ordHom_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.divisorEquiv_apply_toPlace
attribute [local simp] GroundTheory.Arith.SchemeCoh.placeEquiv_apply
attribute [local simp] GroundTheory.FunctionField.Pic.deg_mk
attribute [local simp] GroundTheory.FunctionField.Place.ordHom_apply



set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Order Topology Module MonoidalCategory
universe u
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open GroundTheory.FunctionField
variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]
  [IsNoetherian X] [IsLocallyFactorial X] [IsProper (X ↘ Spec (.of k))]
  [IsFunctionField k X.functionField]
variable (hX : topologicalKrullDim X ≤ 1)
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution :
    divisorEquiv (k := k) hX (canonicalDivisor (k := k) hX) =
      (canonicalDifferential (k := k) (X := X)).divisor := by
  simp [canonicalDivisor]
end GroundTheory.Arith.SchemeCoh
