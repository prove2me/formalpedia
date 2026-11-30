-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.stageX_deep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:14:05.172615+00:00
-- url     : https://prove2.me/submissions/50505239-4c8c-4a95-a793-72c29e10a129

import Mathlib
import Definitions.hex_80.hex_9d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronStar
import Definitions.hex_e1.hex_88.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronIstar
import Theorems.hex_d0.hex_b8.Thm_GroundTheory_Arith_Abelian_StageX_stageY
import Theorems.hex_cc.hex_1b.Thm_GroundTheory_Arith_Abelian_stageY_deep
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
  (W : WeierstrassCurve 𝒪) {π : 𝒪} (hπ : Irreducible π)
include hπ
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {j : ℕ} (hj : 2 ≤ j) (hS : StageX π j W) {x y : 𝒪}
    (e : W.toAffine.Equation x y) (hx : π ^ 2 ∣ x) (hy : π ∣ y) : π ^ j ∣ x ∧ π ^ (j + 1) ∣ y := by
  obtain ⟨⟨X, rfl⟩, ⟨Y, rfl⟩⟩ := stageY_deep W hπ hj (hS.stageY W hπ) e hx hy
  refine ⟨dvd_mul_right _ _, ?_⟩
  obtain ⟨⟨A₁, hA₁⟩, ⟨A₂, hA₂, -⟩, ⟨B₃, hB₃⟩, ⟨B₄, hB₄⟩, ⟨B₆, hB₆⟩⟩ := hS
  rw [equation_iff, hA₁, hA₂, hB₃, hB₄, hB₆] at e
  have hπm : π ^ (2 * j) ≠ 0 := pow_ne_zero _ hπ.ne_zero
  have hY : π ∣ Y ^ 2 := ⟨-A₁ * X * Y - B₃ * Y + π ^ (j - 1) * X ^ 3 + A₂ * X ^ 2 + B₄ * X + B₆,
    mul_left_cancel₀ hπm (by
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      linear_combination e)⟩
  obtain ⟨Y', rfl⟩ := hπ.prime.dvd_of_dvd_pow hY
  exact ⟨Y', by ring⟩
end GroundTheory.Arith.Abelian
