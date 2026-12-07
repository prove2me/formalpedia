-- Prove2me | solution 3 for GroundTheory.Arith.SchemeCoh.principalDivisor_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:48:07.179489+00:00
-- url     : https://prove2.me/submissions/b4ad01ae-756e-4bb1-a369-118a2f0e49bf

import Mathlib
import Definitions.hex_a8.hex_d5.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_WeilDivisor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open CategoryTheory AlgebraicGeometry IsDedekindDomain TopologicalSpace Topology
universe u
variable {X : Scheme.{u}}
variable [IsIntegral X] [IsNoetherian X] [IsNormalScheme X]
theorem solution (f : (X.functionField)ˣ) (x : PrimeDivisor X) :
    principalDivisor (Additive.ofMul f) x = x.ord (f : X.functionField) := by 
  rfl
