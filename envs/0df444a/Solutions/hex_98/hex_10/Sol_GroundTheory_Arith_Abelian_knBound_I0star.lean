-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.knBound_I0star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:32:02.250731+00:00
-- url     : https://prove2.me/submissions/d17abf6c-5d9d-48ab-a313-743a548c302a

import Mathlib
import Definitions.hex_f9.hex_8c.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronBound
import Definitions.hex_80.hex_9d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronStar
import Theorems.hex_80.hex_be.Thm_GroundTheory_Arith_Abelian_pi_sq_dvd_y_of_double_root
import Theorems.hex_04.hex_0e.Thm_GroundTheory_Arith_Abelian_KNBound_mono
import Theorems.hex_d6.hex_b9.Thm_GroundTheory_Arith_Abelian_card_cubicRoots
import Theorems.hex_58.hex_ec.Thm_GroundTheory_Arith_Abelian_coords_eq_of_some_eq
import Theorems.hex_71.hex_ff.Thm_GroundTheory_Arith_Abelian_dvd_iff_residue_eq_zero
import Theorems.hex_f6.hex_bc.Thm_GroundTheory_Arith_Abelian_exists_of_notMem_E0Set
import Theorems.hex_18.hex_cd.Thm_GroundTheory_Arith_Abelian_knBound_of_rel
import Theorems.hex_30.hex_de.Thm_GroundTheory_Arith_Abelian_mem_cubicRoots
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
theorem _root_.solution {A₁ A₂ A₃ A₄ A₆ : 𝒪} (h1 : W.a₁ = π * A₁) (h2 : W.a₂ = π * A₂)
    (h3 : W.a₃ = π ^ 2 * A₃) (h4 : W.a₄ = π ^ 2 * A₄) (h6 : W.a₆ = π ^ 3 * A₆)
    (hD : ∀ x y X : 𝒪, W.toAffine.Equation x y → x = π * X → π ∣ y →
      ¬π ∣ 3 * X ^ 2 + 2 * A₂ * X + A₄) :
    KNBound K W 4 := by
  have d1 : π ∣ W.a₁ := ⟨A₁, h1⟩
  have d2 : π ∣ W.a₂ := ⟨A₂, h2⟩
  have d3 : π ∣ W.a₃ := ⟨π * A₃, by rw [h3]; ring⟩
  have d4 : π ∣ W.a₄ := ⟨π * A₄, by rw [h4]; ring⟩
  have d6 : π ∣ W.a₆ := ⟨π ^ 2 * A₆, by rw [h6]; ring⟩
  have hcard := card_cubicRoots (a := (1 : ResidueField 𝒪)) (b := residue 𝒪 A₂)
    (c := residue 𝒪 A₄) (d := residue 𝒪 A₆) one_ne_zero
  refine (knBound_of_rel K W (cubicRoots 1 (residue 𝒪 A₂) (residue 𝒪 A₄) (residue 𝒪 A₆))
    (fun P c => ∃ (x y X : 𝒪) (h : (curveK K W).Nonsingular (ι x) (ι y)),
      P = Point.some _ _ h ∧ x = π * X ∧ π ∣ y ∧ residue 𝒪 X = c) ?_ ?_).mono K (by omega)
  · intro P hP
    obtain ⟨x, y, h, rfl, e, ⟨X, rfl⟩, dy⟩ := exists_of_notMem_E0Set K W hπ d3 d4 d6 hP
    refine ⟨residue 𝒪 X, mem_cubicRoots one_ne_zero ?_, π * X, y, X, h, rfl, rfl, dy, rfl⟩
    have := (dvd_iff_residue_eq_zero hπ).1 (pi_sq_dvd_y_of_double_root W hπ h1 h2 h3 h4 h6 e rfl dy).2
    simp only [map_add, map_mul, map_pow] at this
    linear_combination this
  · rintro P Q c hP hQ ⟨x, y, X, h, rfl, rfl, dy, rfl⟩ ⟨x', y', X', h', rfl, rfl, dy', hc⟩
    by_contra hPQ
    obtain ⟨hn, hneg⟩ := neg_some_integral K W h'
    have hR := sub_notMem_E0Set K W hPQ
    have hQ' := neg_notMem_E0Set K W hQ
    rw [hneg] at hQ'
    obtain ⟨x₁, y₁, x₂, y₂, x₃, y₃, ℓ, ν, ⟨g₁, e₁⟩, ⟨g₂, e₂⟩, -, -, -, -, -, -, -, -, ⟨X₃, rfl⟩,
      -, ⟨L, rfl⟩, -, l1, -, -, v1, v2, -⟩ := triple_cusp K W hπ d1 d2 d3 d4 d6 hP hQ' hR
        (by rw [← hneg]; abel)
    obtain ⟨rfl, rfl⟩ := coords_eq_of_some_eq K W e₁
    obtain ⟨rfl, rfl⟩ := coords_eq_of_some_eq K W e₂
    have ey := equation_of_map K W h.1
    obtain ⟨hy2, -⟩ := pi_sq_dvd_y_of_double_root W hπ h1 h2 h3 h4 h6 ey rfl dy
    obtain ⟨Y, rfl⟩ := hy2
    have hν : ν = π ^ 2 * (Y - L * X) := by linear_combination -l1
    subst hν
    rw [h1, h2] at v1
    rw [h1, h3, h4] at v2
    have hπ0 := hπ.ne_zero
    have s1 : π ∣ X + X' + X₃ + A₂ := ⟨L ^ 2 + A₁ * L, mul_left_cancel₀ hπ0 (by linear_combination v1)⟩
    have s2 : π ∣ X * X' + X * X₃ + X' * X₃ - A₄ :=
      ⟨-2 * L * (Y - L * X) - A₁ * (Y - L * X) - A₃ * L,
        mul_left_cancel₀ (pow_ne_zero 2 hπ0) (by linear_combination v2)⟩
    have s0 : π ∣ X - X' := by
      rw [dvd_iff_residue_eq_zero hπ, map_sub, hc, sub_self]
    apply hD (π * X) (π ^ 2 * Y) X ey rfl ⟨π * Y, by ring⟩
    have := dvd_sub (dvd_add (dvd_mul_of_dvd_left s0 (X - X₃)) (dvd_mul_of_dvd_right s1 (2 * X))) s2
    convert this using 1; ring
end GroundTheory.Arith.Abelian
