-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.PrimeDivisor.toPlace_valuation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:50:10.849896+00:00
-- url     : https://prove2.me/submissions/06d3bd52-80bb-4acc-a65c-3290ec7a2ba8

import Mathlib
import Definitions.hex_20.hex_ae.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveBase
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_f5.hex_f3.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurvePlaces
import Theorems.hex_a0.hex_2d.Thm_GroundTheory_Arith_SchemeCoh_valuation_eq_of_isEquiv
import Theorems.hex_fa.hex_38.Thm_GroundTheory_FunctionField_Place_valuation_le_one_iff
import Theorems.hex_8e.hex_f9.Thm_GroundTheory_FunctionField_Place_valuation_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open CategoryTheory AlgebraicGeometry Order Topology
open scoped WithZero
universe u
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open GroundTheory.FunctionField
variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]
  [IsLocallyNoetherian X] [IsNormalScheme X]
open GroundTheory.Arith.SchemeCoh.PrimeDivisor
variable [IsFunctionField k X.functionField]
namespace GroundTheory.Arith.SchemeCoh.PrimeDivisor
theorem _root_.solution (Z : PrimeDivisor X) : (Z.toPlace (k := k)).valuation = Z.valuation := by
  refine valuation_eq_of_isEquiv (Place.valuation_surjective _) Z.valuation_surjective ?_
  refine Valuation.isEquiv_of_val_le_one fun f => ?_
  rw [Place.valuation_le_one_iff, mem_toPlace_ring]
end GroundTheory.Arith.SchemeCoh.PrimeDivisor
