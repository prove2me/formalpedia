-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.knBound_IVstar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:24:11.604876+00:00
-- url     : https://prove2.me/submissions/9b5c6493-0dec-41a6-b276-180de5746a00

import Mathlib
import Definitions.hex_f9.hex_8c.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronBound
import Definitions.hex_80.hex_9d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronStar
import Theorems.hex_c8.hex_92.Thm_GroundTheory_Arith_Abelian_star_point
import Theorems.hex_04.hex_0e.Thm_GroundTheory_Arith_Abelian_KNBound_mono
import Theorems.hex_f7.hex_54.Thm_GroundTheory_Arith_Abelian_card_quadRoots
import Theorems.hex_58.hex_ec.Thm_GroundTheory_Arith_Abelian_coords_eq_of_some_eq
import Theorems.hex_71.hex_ff.Thm_GroundTheory_Arith_Abelian_dvd_iff_residue_eq_zero
import Theorems.hex_f6.hex_bc.Thm_GroundTheory_Arith_Abelian_exists_of_notMem_E0Set
import Theorems.hex_18.hex_cd.Thm_GroundTheory_Arith_Abelian_knBound_of_rel
import Theorems.hex_ef.hex_d0.Thm_GroundTheory_Arith_Abelian_mem_quadRoots
import Theorems.hex_66.hex_fc.Thm_GroundTheory_Arith_Abelian_neg_notMem_E0Set
import Theorems.hex_1b.hex_34.Thm_GroundTheory_Arith_Abelian_neg_some_integral
import Theorems.hex_4c.hex_c3.Thm_GroundTheory_Arith_Abelian_sub_notMem_E0Set
import Theorems.hex_58.hex_9d.Thm_GroundTheory_Arith_Abelian_triple_cusp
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
include hπ
local notation "ι" => algebraMap 𝒪 K
namespace GroundTheory.Arith.Abelian
theorem _root_.solution (h1 : π ∣ W.a₁) (h2 : π ^ 2 ∣ W.a₂) {A₃ A₆ : 𝒪} (h3 : W.a₃ = π ^ 2 * A₃)
    (h4 : π ^ 3 ∣ W.a₄) (h6 : W.a₆ = π ^ 4 * A₆)
    (hD : ∀ x y Y : 𝒪, W.toAffine.Equation x y → π ∣ x → y = π ^ 2 * Y → ¬π ∣ 2 * Y + A₃) :
    KNBound K W 3 := by
  have d2 : π ∣ W.a₂ := (dvd_pow_self π two_ne_zero).trans h2
  have d3 : π ∣ W.a₃ := ⟨π * A₃, by rw [h3]; ring⟩
  have d4 : π ∣ W.a₄ := (dvd_pow_self π three_ne_zero).trans h4
  have d6 : π ∣ W.a₆ := ⟨π ^ 3 * A₆, by rw [h6]; ring⟩
  have hcard := card_quadRoots (a := (1 : ResidueField 𝒪)) (b := residue 𝒪 A₃)
    (c := -residue 𝒪 A₆) one_ne_zero
  refine (knBound_of_rel K W (quadRoots 1 (residue 𝒪 A₃) (-residue 𝒪 A₆))
    (fun P c => ∃ (x y Y : 𝒪) (h : (curveK K W).Nonsingular (ι x) (ι y)),
      P = Point.some _ _ h ∧ π ∣ x ∧ y = π ^ 2 * Y ∧ residue 𝒪 Y = c) ?_ ?_).mono K (by omega)
  · intro P hP
    obtain ⟨x, y, h, rfl, e, dx, dy⟩ := exists_of_notMem_E0Set K W hπ d3 d4 d6 hP
    obtain ⟨-, Y, rfl, hQ⟩ := star_point W hπ h1 h2 h3 h4 h6 e dx dy
    refine ⟨residue 𝒪 Y, mem_quadRoots one_ne_zero ?_, x, π ^ 2 * Y, Y, h, rfl, dx, rfl, rfl⟩
    have := (dvd_iff_residue_eq_zero hπ).1 hQ
    simp only [map_sub, map_add, map_mul, map_pow] at this
    linear_combination this
  · rintro P Q c hP hQ ⟨x, y, Y, h, rfl, dx, rfl, rfl⟩ ⟨x', y', Y', h', rfl, dx', rfl, hc⟩
    by_contra hPQ
    obtain ⟨hn, hneg⟩ := neg_some_integral K W h'
    have hR := sub_notMem_E0Set K W hPQ
    have hQ' := neg_notMem_E0Set K W hQ
    rw [hneg] at hQ'
    obtain ⟨x₁, y₁, x₂, y₂, x₃, y₃, ℓ, ν, ⟨g₁, e₁⟩, ⟨g₂, e₂⟩, -, -, -, -, -, -, -, -, -, -,
      ⟨L, rfl⟩, -, l1, l2, -, -, -, -⟩ := triple_cusp K W hπ h1 d2 d3 d4 d6 hP hQ' hR
        (by rw [← hneg]; abel)
    obtain ⟨rfl, rfl⟩ := coords_eq_of_some_eq K W e₁
    obtain ⟨rfl, rfl⟩ := coords_eq_of_some_eq K W e₂
    have ey := equation_of_map K W h.1
    have ey' := equation_of_map K W h'.1
    obtain ⟨⟨X, rfl⟩, -⟩ := star_point W hπ h1 h2 h3 h4 h6 ey dx ⟨π * Y, by ring⟩
    obtain ⟨⟨X', rfl⟩, -⟩ := star_point W hπ h1 h2 h3 h4 h6 ey' dx' ⟨π * Y', by ring⟩
    obtain ⟨A₁, hA₁⟩ := h1
    have hc' : π ∣ Y - Y' := by
      rw [dvd_iff_residue_eq_zero hπ, map_sub, hc, sub_self]
    apply hD _ _ Y ey dx rfl
    rw [hA₁, h3] at l2
    have key : π ^ 2 * (Y + Y' + A₃) = π ^ 2 * (π * (L * (X - X') - A₁ * X')) := by
      linear_combination l1 - l2
    have h5 : π ∣ Y + Y' + A₃ := ⟨_, mul_left_cancel₀ (pow_ne_zero 2 hπ.ne_zero) key⟩
    have := dvd_add h5 hc'
    convert this using 1
    ring
end GroundTheory.Arith.Abelian
