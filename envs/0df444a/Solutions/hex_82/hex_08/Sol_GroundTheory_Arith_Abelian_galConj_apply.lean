-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.galConj_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:57:02.272405+00:00
-- url     : https://prove2.me/submissions/34b8343b-492f-4c24-9b94-e376c31a80a5

import Mathlib
import Definitions.hex_95.hex_59.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_DivisorsPullback
import Definitions.hex_e2.hex_41.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_TorsionGalois
import Definitions.hex_41.hex_ba.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilGaloisFunctionField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine WithZero
open scoped Polynomial.Bivariate
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L] (W₀ : WeierstrassCurve K)
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (σ : L ≃ₐ[K] L)
    (ψ : (W₀.baseChange L).toAffine.FunctionField →ₐ[L] (W₀.baseChange L).toAffine.FunctionField)
    (f : (W₀.baseChange L).toAffine.FunctionField) :
    galConj W₀ σ ψ f = galFF W₀ σ (ψ ((galFF W₀ σ).symm f)) := rfl
end GroundTheory.Arith.Abelian
