-- Prove2me | solution 1 for P2M_GroundTheory_Arith_Abelian_algHom_eq_of_map_genericPoint__d74ac6c6f0e7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:49:55.343325+00:00
-- url     : https://prove2.me/submissions/74d3b27c-9e58-4812-acd1-f755f1c14797

import Mathlib
import Definitions.hex_38.hex_ef.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsTranslate
import Definitions.hex_bd.hex_98.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DualIsogeny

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
universe u
variable {F : Type u} [Field F]
variable (E : WeierstrassCurve F)
variable [E.IsElliptic]
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {L : Type*} [Field L] [Algebra F L] [DecidableEq L]
    {σ τ : E.toAffine.FunctionField →ₐ[F] L}
    (h : Point.map σ (genericPoint E) = Point.map τ (genericPoint E)) : σ = τ := by
  rw [eq_genEval E σ rfl (isGenPt_map_genericPoint E σ), eq_genEval E τ h.symm
    (isGenPt_map_genericPoint E σ)]
end GroundTheory.Arith.Abelian
