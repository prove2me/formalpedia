-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.pointCongr_some
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:12:23.703501+00:00
-- url     : https://prove2.me/submissions/19cd8e6d-19d4-4334-a133-ab7b52c65ef2

import Mathlib
import Definitions.hex_af.hex_ad.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupReduction
import Definitions.hex_78.hex_b7.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_FormalGroupTorsion
import Definitions.hex_2f.hex_b6.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_ReductionTorsion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
noncomputable section
open IsLocalRing
variable {F : Type*} [Field F] [DecidableEq F]
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {W₁ W₂ : WeierstrassCurve F} (h : W₁ = W₂) {x y : F}
    (hxy : W₁.toAffine.Nonsingular x y) :
    pointCongr h (.some x y hxy) = .some x y (h ▸ hxy) := by
  subst h
  rfl
end GroundTheory.Arith.Abelian
