-- Prove2me | solution 2 for GroundTheory.Arith.Abelian.roots_toFinset_sq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:15:05.944772+00:00
-- url     : https://prove2.me/submissions/a42fdabb-c4a0-47ed-873d-b45f240ee784

import Mathlib
import Definitions.hex_03.hex_3d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Isogeny
import Definitions.hex_19.hex_f3.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_IsogenyFrobenius
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine IntermediateField
variable {F : Type*} [Field F] [DecidableEq F] (E : WeierstrassCurve F) [E.IsElliptic]
  (p : ℕ) [hp : Fact p.Prime] [CharP F p]
theorem solution (q : F[X]) : (q ^ 2).roots.toFinset = q.roots.toFinset := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
