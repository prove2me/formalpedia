-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.splitPoly_origin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:05:31.969383+00:00
-- url     : https://prove2.me/submissions/467aceb9-5832-4440-b871-7a291b2488a7

import Mathlib
import Definitions.hex_ac.hex_d7.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronAdditive
import Definitions.hex_28.hex_f3.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronReduction
import Theorems.hex_71.hex_ff.Thm_GroundTheory_Arith_Abelian_dvd_iff_residue_eq_zero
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
  (K : Type*) [Field K] [Algebra 𝒪 K] [IsFractionRing 𝒪 K] [DecidableEq K]
  [DecidableEq (ResidueField 𝒪)] [IsAdicComplete (maximalIdeal 𝒪) 𝒪]
  (W : WeierstrassCurve 𝒪) [(W.map (algebraMap 𝒪 K)).IsElliptic] {π : 𝒪} (hπ : Irreducible π)
local notation "ι" => algebraMap 𝒪 K
include hπ
omit [DecidableEq K] [DecidableEq (ResidueField 𝒪)] [IsAdicComplete (maximalIdeal 𝒪) 𝒪]
  [(W.map (algebraMap 𝒪 K)).IsElliptic]
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {x₀ y₀ : 𝒪}
    (h3 : π ∣ ((⟨1, x₀, 0, y₀⟩ : VariableChange 𝒪) • W).a₃)
    (h4 : π ∣ ((⟨1, x₀, 0, y₀⟩ : VariableChange 𝒪) • W).a₄)
    (h6 : π ∣ ((⟨1, x₀, 0, y₀⟩ : VariableChange 𝒪) • W).a₆) :
    ((C W.c₄ * X ^ 2 + C (W.a₁ * W.c₄) * X - C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄)).map
      (algebraMap 𝒪 (ResidueField 𝒪))) =
      C (residue 𝒪 W.c₄) * (X ^ 2 + C (residue 𝒪 ((⟨1, x₀, 0, y₀⟩ : VariableChange 𝒪) • W).a₁) * X
        - C (residue 𝒪 ((⟨1, x₀, 0, y₀⟩ : VariableChange 𝒪) • W).a₂)) := by
  set W₁ := (⟨1, x₀, 0, y₀⟩ : VariableChange 𝒪) • W
  have e1 : W₁.a₁ = W.a₁ := by simp [W₁, variableChange_a₁]
  have e2 : W₁.a₂ = W.a₂ + 3 * x₀ := by simp [W₁, variableChange_a₂]
  have eb : 54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄ =
      (54 * W₁.b₆ - 3 * W₁.b₂ * W₁.b₄) + W₁.a₂ * W.c₄ := by
    simp only [W₁, variableChange_b₂, variableChange_b₄, variableChange_b₆, variableChange_a₂,
      inv_one, Units.val_one, one_pow, one_mul, WeierstrassCurve.c₄]
    ring
  have hb : π ∣ 54 * W₁.b₆ - 3 * W₁.b₂ * W₁.b₄ := by
    have hb4 : π ∣ W₁.b₄ := by
      rw [WeierstrassCurve.b₄]
      exact dvd_add (dvd_mul_of_dvd_right h4 2) (dvd_mul_of_dvd_right h3 _)
    have hb6 : π ∣ W₁.b₆ := by
      rw [WeierstrassCurve.b₆]
      exact dvd_add (dvd_pow h3 two_ne_zero) (dvd_mul_of_dvd_right h6 4)
    exact dvd_sub (dvd_mul_of_dvd_right hb6 54) (dvd_mul_of_dvd_right hb4 _)
  rw [(dvd_iff_residue_eq_zero hπ)] at hb
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    map_C, map_X, ResidueField.algebraMap_eq]
  rw [eb, map_add, hb, zero_add, ← e1]
  simp only [map_mul]
  ring
end GroundTheory.Arith.Abelian
