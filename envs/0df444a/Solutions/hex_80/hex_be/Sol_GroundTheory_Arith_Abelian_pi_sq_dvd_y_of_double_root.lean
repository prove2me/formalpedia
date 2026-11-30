-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.pi_sq_dvd_y_of_double_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:42:50.501405+00:00
-- url     : https://prove2.me/submissions/cd86b001-16ff-4e42-b216-5e743fdeaa8c

import Mathlib
import Definitions.hex_f9.hex_8c.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronBound
import Definitions.hex_80.hex_9d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronStar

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
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] (W : WeierstrassCurve 𝒪) {π : 𝒪}
  (hπ : Irreducible π)
include hπ
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {A₁ A₂ A₃ A₄ A₆ : 𝒪} (h1 : W.a₁ = π * A₁) (h2 : W.a₂ = π * A₂)
    (h3 : W.a₃ = π ^ 2 * A₃) (h4 : W.a₄ = π ^ 2 * A₄) (h6 : W.a₆ = π ^ 3 * A₆) {x y X : 𝒪}
    (e : W.toAffine.Equation x y) (hx : x = π * X) (dy : π ∣ y) :
    π ^ 2 ∣ y ∧ π ∣ X ^ 3 + A₂ * X ^ 2 + A₄ * X + A₆ := by
  obtain ⟨Y, rfl⟩ := dy
  subst hx
  rw [equation_iff, h1, h2, h3, h4, h6] at e
  have hπ2 : π ^ 2 ≠ 0 := pow_ne_zero _ hπ.ne_zero
  have hY : π ∣ Y ^ 2 := ⟨X ^ 3 + A₂ * X ^ 2 + A₄ * X + A₆ - A₁ * X * Y - A₃ * Y,
    mul_left_cancel₀ hπ2 (by linear_combination e)⟩
  obtain ⟨Y', rfl⟩ := hπ.prime.dvd_of_dvd_pow hY
  refine ⟨⟨Y', by ring⟩, Y' ^ 2 + A₁ * X * Y' + A₃ * Y', ?_⟩
  have hπ3 : π ^ 3 ≠ 0 := pow_ne_zero _ hπ.ne_zero
  exact mul_left_cancel₀ hπ3 (by linear_combination -e)
end GroundTheory.Arith.Abelian
