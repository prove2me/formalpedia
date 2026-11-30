-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.kodairaNeron_bound_of_double_root_y
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:33:21.29036+00:00
-- url     : https://prove2.me/submissions/198e6e2a-520f-4ff0-a193-78b24254fd49

import Mathlib
import Definitions.hex_80.hex_9d.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronStar
import Definitions.hex_e1.hex_88.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_KodairaNeronIstar
import Theorems.hex_cc.hex_1b.Thm_GroundTheory_Arith_Abelian_stageY_deep
import Theorems.hex_70.hex_61.Thm_GroundTheory_Arith_Abelian_stageY_quad
import Theorems.hex_59.hex_58.Thm_GroundTheory_Arith_Abelian_two_not_deep
import Theorems.hex_5a.hex_45.Thm_GroundTheory_Arith_Abelian_not_dvd_of_not_sq_dvd
import Theorems.hex_27.hex_13.Thm_GroundTheory_Arith_Abelian_exists_integral_coords_of_sum_zero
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
theorem _root_.solution {j : ℕ} (hj : 2 ≤ j) (hS : StageY π j W) {A₃ A₆ : 𝒪}
    (h3 : W.a₃ = π ^ j * A₃) (h6 : W.a₆ = π ^ (2 * j) * A₆)
    (hD : ∀ x y Y : 𝒪, W.toAffine.Equation x y → π ^ 2 ∣ x → y = π ^ j * Y →
      ¬π ∣ 2 * Y + A₃) :
    KNBound K W 4 := by
  obtain ⟨d1, ⟨A₂, h2, hA₂⟩, -, h4, -⟩ := hS
  have d3 : π ^ 2 ∣ W.a₃ := ⟨π ^ (j - 2) * A₃, by rw [h3, ← mul_assoc, ← pow_add]; congr 2; omega⟩
  have d4 : π ^ 3 ∣ W.a₄ := (pow_dvd_pow π (by omega)).trans h4
  have d6 : π ^ 4 ∣ W.a₆ :=
    ⟨π ^ (2 * j - 4) * A₆, by rw [h6, ← mul_assoc, ← pow_add]; congr 2; omega⟩
  have c3 : π ∣ W.a₃ := (dvd_pow_self π two_ne_zero).trans d3
  have c4 : π ∣ W.a₄ := (dvd_pow_self π three_ne_zero).trans d4
  have c6 : π ∣ W.a₆ := (dvd_pow_self π four_ne_zero).trans d6
  set s : Finset (Option (ResidueField 𝒪)) :=
    insert none ((quadRoots 1 (residue 𝒪 A₃) (-residue 𝒪 A₆)).image some)
  have hcard : s.card ≤ 3 := by
    have := card_quadRoots (a := (1 : ResidueField 𝒪)) (b := residue 𝒪 A₃)
      (c := -residue 𝒪 A₆) one_ne_zero
    calc s.card ≤ ((quadRoots 1 (residue 𝒪 A₃) (-residue 𝒪 A₆)).image some).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ (quadRoots 1 (residue 𝒪 A₃) (-residue 𝒪 A₆)).card + 1 := by
          gcongr; exact Finset.card_image_le
      _ ≤ 3 := by omega
  refine (knBound_of_rel K W s (fun P t => ∃ (x y : 𝒪) (h : (curveK K W).Nonsingular (ι x) (ι y)),
      P = Point.some _ _ h ∧ π ∣ x ∧ π ∣ y ∧ ((¬π ^ 2 ∣ x ∧ t = none) ∨
        (π ^ 2 ∣ x ∧ ∃ Y, y = π ^ j * Y ∧ t = some (residue 𝒪 Y)))) ?_ ?_).mono K (by omega)
  · intro P hP
    obtain ⟨x, y, h, rfl, e, dx, dy⟩ := exists_of_notMem_E0Set K W hπ c3 c4 c6 hP
    by_cases hx2 : π ^ 2 ∣ x
    · obtain ⟨⟨X, rfl⟩, ⟨Y, rfl⟩⟩ := stageY_deep W hπ hj ⟨d1, ⟨A₂, h2, hA₂⟩,
        ⟨A₃, h3⟩, h4, ⟨A₆, h6⟩⟩ e hx2 dy
      refine ⟨some (residue 𝒪 Y), Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ?_), _, _,
        h, rfl, dx, dy, Or.inr ⟨hx2, Y, rfl, rfl⟩⟩
      apply mem_quadRoots one_ne_zero
      have := (dvd_iff_residue_eq_zero hπ).1 (stageY_quad W hπ (by omega)
        ⟨d1, ⟨A₂, h2, hA₂⟩, ⟨A₃, h3⟩, h4, ⟨A₆, h6⟩⟩ h3 h6 e)
      simp only [map_sub, map_add, map_mul, map_pow] at this
      linear_combination this
    · exact ⟨none, Finset.mem_insert_self _ _, x, y, h, rfl, dx, dy, Or.inl ⟨hx2, rfl⟩⟩
  · rintro P Q t hP hQ ⟨x, y, h, rfl, dx, dy, hPt⟩ ⟨x', y', h', rfl, dx', dy', hQt⟩
    by_contra hPQ
    obtain ⟨hn, hneg⟩ := neg_some_integral K W h'
    have hR := sub_notMem_E0Set K W hPQ
    have hQ' := neg_notMem_E0Set K W hQ
    rw [hneg] at hQ'
    have hsum : Point.some _ _ h + Point.some _ _ hn +
        (Point.some _ _ h' - Point.some _ _ h : (curveK K W).Point) = 0 := by
      rw [← hneg]; abel
    rcases hPt with ⟨hxn, rfl⟩ | ⟨hx2, Y, rfl, rfl⟩ <;>
      rcases hQt with ⟨hxn', ht⟩ | ⟨hx2', Y', rfl, ht⟩
    · obtain ⟨X₁, y₁, X₂, y₂, X₃, y₃, ⟨g₁, e₁⟩, ⟨g₂, e₂⟩, -, -, s2, s3⟩ :=
        exists_integral_coords_of_sum_zero K W hπ d1 h2 d3 d4 d6 hP hQ' hR hsum
      obtain ⟨rfl, rfl⟩ := coords_eq_of_some_eq K W e₁
      obtain ⟨hx', -⟩ := coords_eq_of_some_eq K W e₂
      subst hx'
      exact two_not_deep hπ (not_dvd_of_not_sq_dvd hπ hxn)
        (not_dvd_of_not_sq_dvd hπ hxn') s2 s3
    · exact absurd ht (by simp)
    · exact absurd ht (by simp)
    · simp only [Option.some.injEq] at ht
      have ey := equation_of_map K W h.1
      have ey' := equation_of_map K W h'.1
      obtain ⟨⟨Xd, rfl⟩, -⟩ := stageY_deep W hπ hj ⟨d1, ⟨A₂, h2, hA₂⟩, ⟨A₃, h3⟩, h4, ⟨A₆, h6⟩⟩
        ey hx2 dy
      obtain ⟨⟨Xd', rfl⟩, -⟩ := stageY_deep W hπ hj ⟨d1, ⟨A₂, h2, hA₂⟩, ⟨A₃, h3⟩, h4, ⟨A₆, h6⟩⟩
        ey' hx2' dy'
      obtain ⟨x₁, y₁, x₂, y₂, x₃, y₃, ℓ, ν, ⟨g₁, e₁⟩, ⟨g₂, e₂⟩, -, -, -, -, -, -, -, -, -, -,
        ⟨L, rfl⟩, -, l1, l2, -, -, -, -⟩ :=
        triple_cusp K W hπ d1 ⟨A₂, h2⟩ c3 c4 c6 hP hQ' hR hsum
      obtain ⟨rfl, rfl⟩ := coords_eq_of_some_eq K W e₁
      obtain ⟨rfl, rfl⟩ := coords_eq_of_some_eq K W e₂
      obtain ⟨A₁, hA₁⟩ := d1
      have hc' : π ∣ Y - Y' := by
        rw [dvd_iff_residue_eq_zero hπ, map_sub, ht, sub_self]
      apply hD _ _ Y ey hx2 rfl
      rw [hA₁, h3] at l2
      have key : π ^ j * (Y + Y' + A₃) = π ^ j * (π * (L * (Xd - Xd') - A₁ * Xd')) := by
        linear_combination l1 - l2
      have h5 : π ∣ Y + Y' + A₃ := ⟨_, mul_left_cancel₀ (pow_ne_zero j hπ.ne_zero) key⟩
      have := dvd_add h5 hc'
      convert this using 1
      ring
end GroundTheory.Arith.Abelian
