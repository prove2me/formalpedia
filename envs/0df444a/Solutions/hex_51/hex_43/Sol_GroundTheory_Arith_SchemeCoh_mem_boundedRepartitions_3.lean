-- Prove2me | solution 3 for GroundTheory.Arith.SchemeCoh.mem_boundedRepartitions
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:05:41.990053+00:00
-- url     : https://prove2.me/submissions/e0564106-801e-4761-9d9d-2f58cb35f469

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
theorem solution (D : WeilDivisor X) (a : repartitions k X) :
    a ∈ boundedRepartitions k D ↔ ∀ Z : PrimeDivisor X, a.1 Z ∈ Z.divisorSubgroup D := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold PrimeDivisor; try unfold Z.divisorSubgroup; first | tauto | simp_all | grind | aesop)
