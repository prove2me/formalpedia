-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.mem_pointSubgroup_of_eq_genericPoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:29:59.529377+00:00
-- url     : https://prove2.me/submissions/e8d17474-1712-467b-8734-56b323e85378

import Mathlib
import Definitions.hex_20.hex_ae.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveBase
import Definitions.hex_45.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_SheafHFlasque
import Definitions.hex_a5.hex_8a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveCohomologySheaves

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Topology
universe u
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
variable {X : Scheme.{u}}
variable [IsIntegral X] [IsNoetherian X] [IsNormalScheme X] (D : WeilDivisor X)
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution {x : X} (hx : x = genericPoint X) (c : X.functionField) :
    c ∈ pointSubgroup D x := by
  subst hx
  rw [mem_pointSubgroup_iff]
  intro h
  exact absurd rfl (PrimeDivisor.ofPoint (genericPoint X) h).point_ne_genericPoint
end GroundTheory.Arith.SchemeCoh
