-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.map_constPoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:19:34.334748+00:00
-- url     : https://prove2.me/submissions/7ea3e757-c6c4-4688-894e-92f58e3d298d

import Mathlib
import Definitions.hex_bb.hex_d1.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsValuation
import Definitions.hex_03.hex_3d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_Isogeny
import Definitions.hex_38.hex_ef.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsTranslate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.CoordinateRing
  IsDedekindDomain WithZero
open scoped nonZeroDivisors
universe u
variable {F : Type u} [Field F] [DecidableEq F] (W : WeierstrassCurve F)
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (ψ : W.toAffine.FunctionField →ₐ[F] W.toAffine.FunctionField)
    (R : W.toAffine.Point) : Point.map ψ (constPoint W R) = constPoint W R := by
  have h := Point.map_map (W' := W) (Algebra.ofId F W.toAffine.FunctionField) ψ R
  have e : ψ.comp (Algebra.ofId F W.toAffine.FunctionField) = Algebra.ofId F _ :=
    Subsingleton.elim _ _
  rw [e] at h
  exact h
end GroundTheory.Arith.Abelian
