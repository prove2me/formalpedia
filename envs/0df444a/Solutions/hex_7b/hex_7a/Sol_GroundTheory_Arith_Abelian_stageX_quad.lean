-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.stageX_quad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:49:30.718163+00:00
-- url     : https://prove2.me/submissions/19e95a7f-b7c1-4d23-be90-b4e7b4210481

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
theorem _root_.solution {j : ℕ} (hj : 2 ≤ j) (hS : StageX π j W) {A₂ A₄ A₆ : 𝒪}
    (h2 : W.a₂ = π * A₂) (h4 : W.a₄ = π ^ (j + 1) * A₄) (h6 : W.a₆ = π ^ (2 * j + 1) * A₆)
    {X Y : 𝒪} (e : W.toAffine.Equation (π ^ j * X) (π ^ (j + 1) * Y)) :
    π ∣ A₂ * X ^ 2 + A₄ * X + A₆ := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
  obtain ⟨⟨A₁, hA₁⟩, -, ⟨B₃, hB₃⟩, -, -⟩ := hS
  rw [equation_iff, hA₁, h2, hB₃, h4, h6] at e
  have hπm : π ^ (2 * (i + 2) + 1) ≠ 0 := pow_ne_zero _ hπ.ne_zero
  exact ⟨Y ^ 2 + A₁ * X * Y + B₃ * Y - π ^ i * X ^ 3,
    mul_left_cancel₀ hπm (by linear_combination -e)⟩
end GroundTheory.Arith.Abelian
