-- Prove2me | solution 2 for GroundTheory.Arith.SchemeCoh.placeEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:58:36.167037+00:00
-- url     : https://prove2.me/submissions/cb40bdb7-cb92-44c3-9f2b-3ee6828aada3

import Mathlib
import Definitions.hex_20.hex_ae.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurveBase
import Definitions.hex_ae.hex_b7.Def_GroundTheory_FunctionField_PlaceDefs
import Definitions.hex_f5.hex_f3.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_CurvePlaces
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
variable [IsProper (X ↘ Spec (.of k))]
theorem solution (hX : topologicalKrullDim X ≤ 1) (Z : PrimeDivisor X) :
    placeEquiv (k := k) hX Z = Z.toPlace := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold Z.toPlace; first | rfl | simp_all | ring | omega | grind | aesop)
