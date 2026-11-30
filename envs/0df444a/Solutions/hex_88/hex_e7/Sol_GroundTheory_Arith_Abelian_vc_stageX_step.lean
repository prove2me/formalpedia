-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.vc_stageX_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:49:32.924701+00:00
-- url     : https://prove2.me/submissions/e6f3f9f3-13be-47b5-8d15-a7cb7d9759f4

import Mathlib
import Definitions.hex_80.hex_9d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronStar
import Definitions.hex_e1.hex_88.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronIstar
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
theorem _root_.solution {j : ℕ} (hj : 2 ≤ j) (hS : StageX π j W) {A₂ A₄ A₆ : 𝒪}
    (h2 : W.a₂ = π * A₂) (h4 : W.a₄ = π ^ (j + 1) * A₄) (h6 : W.a₆ = π ^ (2 * j + 1) * A₆)
    {X₁ : 𝒪} (hQ : π ∣ A₂ * X₁ ^ 2 + A₄ * X₁ + A₆) (hD : π ∣ 2 * A₂ * X₁ + A₄) :
    StageY π (j + 1) ((⟨1, π ^ j * X₁, 0, 0⟩ : VariableChange 𝒪) • W) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
  obtain ⟨⟨A₁, hA₁⟩, ⟨A₂', hA₂', hA₂''⟩, ⟨B₃, hB₃⟩, -, -⟩ := hS
  have hAA : A₂' = A₂ := mul_left_cancel₀ hπ.ne_zero (hA₂'.symm.trans h2)
  subst hAA
  obtain ⟨Z, hZ⟩ := hD
  obtain ⟨Z', hZ'⟩ := hQ
  simp only [StageY, variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    variableChange_a₆, inv_one, Units.val_one, one_pow, one_mul]
  rw [hA₁, h2, hB₃, h4, h6]
  refine ⟨⟨A₁, by ring⟩, ⟨A₂' + 3 * π ^ (i + 1) * X₁, by ring, ?_⟩, ⟨B₃ + X₁ * A₁, by ring⟩,
    ⟨Z + 3 * π ^ i * X₁ ^ 2, ?_⟩, ⟨Z' + π ^ i * X₁ ^ 3, ?_⟩⟩
  · intro h
    apply hA₂''
    have := dvd_sub h (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self π
      (Nat.succ_ne_zero i)) 3) X₁)
    simpa using this
  · linear_combination π ^ (i + 3) * hZ
  · linear_combination π ^ (2 * (i + 2) + 1) * hZ'
end GroundTheory.Arith.Abelian
