-- Prove2me | solution 2 for GroundTheory.Arith.Abelian.mem_frobImage
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:48:50.342717+00:00
-- url     : https://prove2.me/submissions/94946060-e72a-43ab-8a12-7b8c8ca7c67f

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
variable {F : Type*} [Field F] (E : WeierstrassCurve F) (p : ℕ) [hp : Fact p.Prime] [CharP F p]
variable [PerfectRing F p]
theorem solution {K : IntermediateField F E.toAffine.FunctionField}
    {z : E.toAffine.FunctionField} : z ∈ frobImage E p K ↔ ∃ g ∈ K, g ^ p = z := by 
  exact Iff.rfl
