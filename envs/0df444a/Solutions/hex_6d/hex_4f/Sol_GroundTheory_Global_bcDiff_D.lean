-- Prove2me | solution 1 for GroundTheory.Global.bcDiff_D
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:00:52.181369+00:00
-- url     : https://prove2.me/submissions/2ef609d3-5531-4dd5-890b-38db21c221b3

import Mathlib
import Definitions.hex_5a.hex_17.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialConstant
import Definitions.hex_1b.hex_4b.Def_GroundTheory_GlobalFields_ComplexMultiplication_DifferentialBaseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open Polynomial KaehlerDifferential GroundTheory.Arith.Abelian IntermediateField
open WeierstrassCurve.Affine (Point equation_iff)
universe u
variable {F F' : Type u} [Field F] [Field F'] [Algebra F F']
variable (E : WeierstrassCurve F) [E.IsElliptic]
omit [E.IsElliptic]
namespace GroundTheory.Global
theorem _root_.solution (a : E.toAffine.FunctionField) :
    bcDiff (F' := F') E (D F _ a) = D F' _ (bcEmb (F' := F') E a) := by
  let _ : Algebra E.toAffine.FunctionField (E.baseChange F').toAffine.FunctionField :=
    (bcEmb (F' := F') E).toRingHom.toAlgebra
  have _ : IsScalarTower F E.toAffine.FunctionField (E.baseChange F').toAffine.FunctionField :=
    IsScalarTower.of_algebraMap_eq fun a => ((bcEmb (F' := F') E).commutes a).symm
  exact KaehlerDifferential.map_D F F' _ _ a
end GroundTheory.Global
