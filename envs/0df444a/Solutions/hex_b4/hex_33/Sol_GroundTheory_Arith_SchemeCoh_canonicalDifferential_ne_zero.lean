-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.canonicalDifferential_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:33:04.762571+00:00
-- url     : https://prove2.me/submissions/024c5e5e-5852-4b75-adbe-b497bf00079b

import Mathlib
import Definitions.hex_9d.hex_c3.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveDivisors
import Definitions.hex_fb.hex_75.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveProper
import Definitions.hex_57.hex_97.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorTensor
import Definitions.hex_05.hex_82.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorInvertible
import Definitions.hex_d8.hex_bb.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisorPicard
import Definitions.hex_8e.hex_c1.Def_GroundTheory_FunctionField_DivisorDegree
import Definitions.hex_c8.hex_01.Def_GroundTheory_FunctionField_WeilDifferential
import Definitions.hex_27.hex_e4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveCanonical
import Theorems.hex_df.hex_e5.Thm_GroundTheory_FunctionField_WeilDifferential_exists_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Order Topology Module MonoidalCategory
universe u
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open GroundTheory.FunctionField
variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]
  [IsNoetherian X] [IsLocallyFactorial X] [IsProper (X ↘ Spec (.of k))]
  [IsFunctionField k X.functionField]
variable (hX : topologicalKrullDim X ≤ 1)
omit [AlgebraicGeometry.IsNoetherian X] [IsLocallyFactorial X] [IsProper (X ↘ Spec (.of k))]
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution : canonicalDifferential (k := k) (X := X) ≠ 0 :=
  (WeilDifferential.exists_ne_zero (k := k) (K := X.functionField)).choose_spec
end GroundTheory.Arith.SchemeCoh
