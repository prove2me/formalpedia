-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.mem_boundedRepartitions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:13:43.34528+00:00
-- url     : https://prove2.me/submissions/3cdece70-d712-449d-ae58-3f3e72b2b08c

import Mathlib
import Definitions.hex_63.hex_d3.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveCohomology
import Definitions.hex_1e.hex_9c.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_QuotEqZeroOfNotPrimeDivisor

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
variable [IsIntegral X] [IsNoetherian X] [IsNormalScheme X]
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution (D : WeilDivisor X) (a : repartitions k X) :
    a ∈ boundedRepartitions k D ↔ ∀ Z : PrimeDivisor X, a.1 Z ∈ Z.divisorSubgroup D := Iff.rfl
end GroundTheory.Arith.SchemeCoh
