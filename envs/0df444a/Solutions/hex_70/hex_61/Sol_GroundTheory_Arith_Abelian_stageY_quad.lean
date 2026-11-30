-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.stageY_quad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:49:33.240204+00:00
-- url     : https://prove2.me/submissions/9375ac33-6d4e-4cb0-84bc-850e8b449b36

import Mathlib
import Definitions.hex_80.hex_9d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronStar
import Definitions.hex_e1.hex_88.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronIstar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing Polynomial
noncomputable section
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (W : WeierstrassCurve 𝒪) {π : 𝒪} (hπ : Irreducible π)
include hπ
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {j : ℕ} (hj : 1 ≤ j) (hS : StageY π j W) {A₃ A₆ : 𝒪} (h3 : W.a₃ = π ^ j * A₃)
    (h6 : W.a₆ = π ^ (2 * j) * A₆) {X Y : 𝒪} (e : W.toAffine.Equation (π ^ j * X) (π ^ j * Y)) :
    π ∣ Y ^ 2 + A₃ * Y - A₆ := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  obtain ⟨⟨A₁, hA₁⟩, ⟨A₂, hA₂, -⟩, -, ⟨B₄, hB₄⟩, -⟩ := hS
  rw [equation_iff, hA₁, hA₂, h3, hB₄, h6] at e
  have hπm : π ^ (2 * (i + 1)) ≠ 0 := pow_ne_zero _ hπ.ne_zero
  exact ⟨-A₁ * X * Y + π ^ i * X ^ 3 + A₂ * X ^ 2 + B₄ * X,
    mul_left_cancel₀ hπm (by linear_combination e)⟩
end GroundTheory.Arith.Abelian
