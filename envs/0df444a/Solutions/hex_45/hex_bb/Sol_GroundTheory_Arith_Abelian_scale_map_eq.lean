-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.scale_map_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:05:42.432154+00:00
-- url     : https://prove2.me/submissions/cd530f53-e4b5-429a-8c39-f421e655bb45

import Mathlib
import Definitions.hex_ac.hex_d7.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronAdditive
import Definitions.hex_28.hex_f3.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronReduction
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
variable {𝒪 : Type*} [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪]
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] (W : WeierstrassCurve 𝒪)
  {π : 𝒪} (hπ : Irreducible π)
local notation "ι" => algebraMap 𝒪 K
include hπ
omit hπ
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (V : WeierstrassCurve 𝒪) (b₁ b₂ b₃ b₄ b₆ : 𝒪) (hπK : ι π ≠ 0)
    (h1 : V.a₁ = π * b₁) (h2 : V.a₂ = π ^ 2 * b₂) (h3 : V.a₃ = π ^ 3 * b₃)
    (h4 : V.a₄ = π ^ 4 * b₄) (h6 : V.a₆ = π ^ 6 * b₆) :
    (⟨Units.mk0 (ι π) hπK, 0, 0, 0⟩ : VariableChange K) • V.map (algebraMap 𝒪 K) =
      (⟨b₁, b₂, b₃, b₄, b₆⟩ : WeierstrassCurve 𝒪).map (algebraMap 𝒪 K) := by
  rw [variableChange_def]
  ext
  · simp only [WeierstrassCurve.map_a₁, h1, map_mul, Units.val_inv_eq_inv_val, Units.val_mk0]
    field_simp; ring
  · simp only [WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₁, h2, map_mul, map_pow,
      Units.val_inv_eq_inv_val, Units.val_mk0]
    field_simp; ring
  · simp only [WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₁, h3, map_mul, map_pow,
      Units.val_inv_eq_inv_val, Units.val_mk0]
    field_simp; ring
  · simp only [WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₁, h4, map_mul, map_pow, Units.val_inv_eq_inv_val, Units.val_mk0]
    field_simp; ring
  · simp only [WeierstrassCurve.map_a₆, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₃,
      WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₁, h6, map_mul, map_pow,
      Units.val_inv_eq_inv_val, Units.val_mk0]
    field_simp; ring
end GroundTheory.Arith.Abelian
