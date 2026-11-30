-- Prove2me | solution 1 for GlobalTheory.PinchPoints.ring_lift_of_isPullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:21:28.060829+00:00
-- url     : https://prove2.me/submissions/c790f2c5-cd80-40e6-a6ba-79a28b4dcdd3

import Mathlib
import Definitions.hex_d1.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointsOfSchemeOverArtinianFibreProduct

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open GlobalTheory GlobalTheory.PinchPoints
namespace GlobalTheory.PinchPoints
theorem _root_.solution {P R₁ R₂ R₀ : CommRingCat.{0}} {f₁ : P ⟶ R₁} {f₂ : P ⟶ R₂}
    {g₁ : R₁ ⟶ R₀} {g₂ : R₂ ⟶ R₀} (h : IsPullback f₁ f₂ g₁ g₂) (a : R₁) (b : R₂)
    (hab : g₁ a = g₂ b) : ∃ x : P, f₁ x = a ∧ f₂ x = b :=
  ((Types.isPullback_iff _ _ _ _).1 (h.map (forget CommRingCat))).2.2 a b hab
end GlobalTheory.PinchPoints
