-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.triple_cusp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:14:36.953674+00:00
-- url     : https://prove2.me/submissions/b0e8f8ee-3c38-4e16-ba80-f43ae61fabd7

import Mathlib
import Definitions.hex_af.hex_05.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronLine
import Definitions.hex_f9.hex_8c.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronBound
import Theorems.hex_f2.hex_f0.Thm_GroundTheory_Arith_Abelian_triple_origin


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
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] [DecidableEq K]
  [DecidableEq (ResidueField 𝒪)] [IsAdicComplete (maximalIdeal 𝒪) 𝒪]
variable (W : WeierstrassCurve 𝒪) [(W.map (algebraMap 𝒪 K)).IsElliptic]
local notation "ι" => algebraMap 𝒪 K
variable {π : 𝒪} (hπ : Irreducible π)
include hπ
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (h1 : π ∣ W.a₁) (h2 : π ∣ W.a₂) (h3 : π ∣ W.a₃) (h4 : π ∣ W.a₄)
    (h6 : π ∣ W.a₆) {P₁ P₂ P₃ : (curveK K W).Point} (hP₁ : P₁ ∉ E0Set K W)
    (hP₂ : P₂ ∉ E0Set K W) (hP₃ : P₃ ∉ E0Set K W) (hs : P₁ + P₂ + P₃ = 0) :
    ∃ x₁ y₁ x₂ y₂ x₃ y₃ ℓ ν : 𝒪,
      (∃ h, P₁ = Point.some (ι x₁) (ι y₁) h) ∧ (∃ h, P₂ = Point.some (ι x₂) (ι y₂) h) ∧
      (∃ h, P₃ = Point.some (ι x₃) (ι y₃) h) ∧
      W.toAffine.Equation x₁ y₁ ∧ W.toAffine.Equation x₂ y₂ ∧ W.toAffine.Equation x₃ y₃ ∧
      π ∣ x₁ ∧ π ∣ y₁ ∧ π ∣ x₂ ∧ π ∣ y₂ ∧ π ∣ x₃ ∧ π ∣ y₃ ∧ π ∣ ℓ ∧ π ∣ ν ∧
      y₁ = ℓ * x₁ + ν ∧ y₂ = ℓ * x₂ + ν ∧ y₃ = ℓ * x₃ + ν ∧
      x₁ + x₂ + x₃ = ℓ ^ 2 + W.a₁ * ℓ - W.a₂ ∧
      x₁ * x₂ + x₁ * x₃ + x₂ * x₃ = W.a₄ - 2 * ℓ * ν - W.a₁ * ν - W.a₃ * ℓ ∧
      x₁ * x₂ * x₃ = ν ^ 2 + W.a₃ * ν - W.a₆ := by
  obtain ⟨x₁, y₁, x₂, y₂, x₃, y₃, ℓ, ν, p₁, p₂, p₃, e₁, e₂, e₃, dx₁, dy₁, dx₂, dy₂, dx₃, dy₃,
    l1, l2, l3, v1, v2, v3⟩ := triple_origin K W hπ h3 h4 h6 hP₁ hP₂ hP₃ hs
  have hℓ : π ∣ ℓ := by
    apply hπ.prime.dvd_of_dvd_pow (n := 2)
    have : ℓ ^ 2 = (x₁ + x₂ + x₃) - W.a₁ * ℓ + W.a₂ := by linear_combination -v1
    rw [this]
    exact dvd_add (dvd_sub (dvd_add (dvd_add dx₁ dx₂) dx₃) (h1.mul_right _)) h2
  have hν : π ∣ ν := by
    have : ν = y₁ - ℓ * x₁ := by linear_combination -l1
    rw [this]
    exact dvd_sub dy₁ (hℓ.mul_right _)
  exact ⟨x₁, y₁, x₂, y₂, x₃, y₃, ℓ, ν, p₁, p₂, p₃, e₁, e₂, e₃, dx₁, dy₁, dx₂, dy₂, dx₃, dy₃,
    hℓ, hν, l1, l2, l3, v1, v2, v3⟩
end GroundTheory.Arith.Abelian
