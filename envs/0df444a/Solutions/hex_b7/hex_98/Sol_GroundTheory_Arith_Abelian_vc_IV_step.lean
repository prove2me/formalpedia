-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.vc_IV_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:43:37.128319+00:00
-- url     : https://prove2.me/submissions/9a296615-c7c2-442e-b606-d0a9c0f6f031

import Mathlib
import Definitions.hex_af.hex_05.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronLine
import Definitions.hex_f9.hex_8c.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronBound
import Theorems.hex_0b.hex_92.Thm_GroundTheory_Arith_Abelian_dvd_quad_IV
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open WeierstrassCurve WeierstrassCurve.Affine IsLocalRing Polynomial
noncomputable section
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] (W : WeierstrassCurve 𝒪) {π : 𝒪}
  (hπ : Irreducible π)
include hπ
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (h1 : π ∣ W.a₁) (h2 : π ∣ W.a₂) {A₃ A₆ : 𝒪} (h3 : W.a₃ = π * A₃)
    (h4 : π ^ 2 ∣ W.a₄) (h6 : W.a₆ = π ^ 2 * A₆) {x₁ y₁ Y₁ : 𝒪} (e : W.toAffine.Equation x₁ y₁)
    (dx : π ∣ x₁) (hy : y₁ = π * Y₁) (hD : π ∣ 2 * Y₁ + A₃) :
    let W' := (⟨1, 0, 0, y₁⟩ : VariableChange 𝒪) • W
    π ∣ W'.a₁ ∧ π ∣ W'.a₂ ∧ π ^ 2 ∣ W'.a₃ ∧ π ^ 2 ∣ W'.a₄ ∧ π ^ 3 ∣ W'.a₆ := by
  have hQ := dvd_quad_IV W hπ h1 h2 h3 h4 h6 e dx hy
  intro W'
  simp only [W', variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, inv_one, Units.val_one, one_pow, one_mul]
  obtain ⟨A₁, hA₁⟩ := h1
  obtain ⟨A₂, hA₂⟩ := h2
  obtain ⟨A₄, hA₄⟩ := h4
  obtain ⟨Z, hZ⟩ := hD
  obtain ⟨Z', hZ'⟩ := hQ
  subst hy
  refine ⟨⟨A₁, by rw [hA₁]; ring⟩, ⟨A₂ - 0 * A₁, by rw [hA₂, hA₁]; ring⟩, ⟨Z, ?_⟩,
    ⟨A₄ - Y₁ * A₁, ?_⟩, ⟨-Z', ?_⟩⟩
  · rw [h3]; linear_combination π * hZ
  · rw [hA₄, hA₁]; ring
  · rw [h6, h3]; linear_combination (-π ^ 2) * hZ'
end GroundTheory.Arith.Abelian
