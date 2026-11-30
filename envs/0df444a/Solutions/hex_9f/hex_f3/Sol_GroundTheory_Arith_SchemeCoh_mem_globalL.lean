-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.mem_globalL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:55:42.75184+00:00
-- url     : https://prove2.me/submissions/e90ddd7b-cf43-4742-9d92-e9803fd78edc

import Mathlib
import Definitions.hex_a5.hex_8a.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveCohomologySheaves
import Definitions.hex_ef.hex_8e.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CechNaturality_CechFunctor
import Definitions.hex_63.hex_d3.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveCohomology

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Topology
universe w' u
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
variable [IsIntegral X] [IsLocallyNoetherian X] [IsNormalScheme X]
  [HasExt.{w'} (Sheaf (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u})]
omit [HasExt.{w'} (Sheaf (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{u})]
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (D : WeilDivisor X) (f : X.functionField) :
    f ∈ globalL k D ↔ ∀ Z : PrimeDivisor X, Z.valuation f ≤ WithZero.exp (D Z) := Iff.rfl
end GroundTheory.Arith.SchemeCoh
