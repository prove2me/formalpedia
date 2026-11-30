-- Prove2me | solution 1 for GlobalTheory.LieIwasawa.decomp_of_involution
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:32:56.683266+00:00
-- url     : https://prove2.me/submissions/11613853-127c-4d34-a206-0dd94ea2651c

import Mathlib
import Definitions.hex_55.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieAlgebraVectorDecomposition
import Theorems.hex_bd.hex_89.Thm_GlobalTheory_LieIwasawa_star_sd
import Theorems.hex_95.hex_10.Thm_GlobalTheory_LieIwasawa_orth
import Theorems.hex_93.hex_0f.Thm_GlobalTheory_LieIwasawa_exists_skew

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix ComplexOrder
open GlobalTheory GlobalTheory.LieIwasawa
variable {n : ℕ}
namespace GlobalTheory.LieIwasawa
theorem _root_.solution (D : Matrix (Fin n) (Fin n) ℂ) (hD : Dᴴ = D) (hDD : D * D = 1)
    (x : Fin n → ℂ) (hx : star x ⬝ᵥ D *ᵥ x = 0) (X : Matrix (Fin n) (Fin n) ℂ)
    (hX : Xᴴ * D + D * X = 0) :
    ∃ (Z : Matrix (Fin n) (Fin n) ℂ) (c : ℂ), Zᴴ = -Z ∧ Zᴴ * D + D * Z = 0 ∧
      (X - Z) *ᵥ x = c • x := by
  have split : ∀ y : Fin n → ℂ, ∃ a b : Fin n → ℂ, D *ᵥ a = a ∧ D *ᵥ b = -b ∧ y = a + b := by
    intro y
    refine ⟨(1/2 : ℂ) • (y + D *ᵥ y), (1/2 : ℂ) • (y - D *ᵥ y), ?_, ?_, ?_⟩
    · rw [Matrix.mulVec_smul, Matrix.mulVec_add, Matrix.mulVec_mulVec, hDD, Matrix.one_mulVec,
        add_comm]
    · rw [Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hDD, Matrix.one_mulVec]
      module
    · module
  by_cases h0 : x = 0
  · exact ⟨0, 0, by simp, by simp, by simp [h0]⟩
  obtain ⟨p, m, hp, hm, hxs⟩ := split x
  obtain ⟨a, b, ha, hb, hv⟩ := split (X *ᵥ x)
  have hDx : D *ᵥ x = p - m := by rw [hxs, Matrix.mulVec_add, hp, hm, sub_eq_add_neg]
  have hDv : D *ᵥ (X *ᵥ x) = a - b := by rw [hv, Matrix.mulVec_add, ha, hb, sub_eq_add_neg]
  obtain ⟨pm, mp⟩ := orth D hD p m hp hm
  obtain ⟨pb, bp⟩ := orth D hD p b hp hb
  obtain ⟨am, ma⟩ := orth D hD a m ha hm
  have hrho : star p ⬝ᵥ p = star m ⬝ᵥ m := by
    rw [hDx, hxs] at hx
    simp only [star_add, add_dotProduct, dotProduct_sub, pm, mp] at hx
    linear_combination hx
  have hp0 : star p ⬝ᵥ p ≠ 0 := by
    intro h
    have h' := h
    rw [hrho] at h'
    rw [dotProduct_star_self_eq_zero] at h h'
    exact h0 (by rw [hxs, h, h', add_zero])
  have hm0 : star m ⬝ᵥ m ≠ 0 := hrho ▸ hp0
  have hkey : star a ⬝ᵥ p + star p ⬝ᵥ a = star b ⬝ᵥ m + star m ⬝ᵥ b := by
    have h1 : star x ⬝ᵥ (Xᴴ * D + D * X) *ᵥ x = 0 := by simp [hX]
    rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec (star x) Xᴴ, ← Matrix.star_mulVec, hDx, hDv, hv] at h1
    nth_rewrite 1 [hxs] at h1
    simp only [star_add, add_dotProduct, dotProduct_sub, pb, bp, am, ma] at h1
    linear_combination h1
  set r := star p ⬝ᵥ p with hr
  set l : ℂ := (star a ⬝ᵥ p + star p ⬝ᵥ a) / (2 * r) with hl
  have hrs : star r = r := by
    rw [hr, star_sd]
  have hls : star l = l := by
    have e1 : star (star a ⬝ᵥ p) = star p ⬝ᵥ a := by rw [star_sd]
    have e2 : star (star p ⬝ᵥ a) = star a ⬝ᵥ p := by rw [star_sd]
    rw [hl, star_div₀, star_add, e1, e2, star_mul', hrs, add_comm]
    simp
  have hl2 : l * (2 * r) = star a ⬝ᵥ p + star p ⬝ᵥ a := by
    rw [hl]; field_simp
  obtain ⟨Z₁, s1, c1, e1, k1⟩ := exists_skew D hD 1 (by simp) (a - l • p) p
    (by rw [Matrix.mulVec_sub, Matrix.mulVec_smul, ha, hp, one_smul]) (by rw [hp, one_smul]) hp0
    (by
      simp only [star_sub, star_smul, hls, dotProduct_sub, sub_dotProduct, dotProduct_smul,
        smul_dotProduct, smul_eq_mul, ← hr]
      linear_combination -hl2)
  obtain ⟨Z₂, s2, c2, e2, k2⟩ := exists_skew D hD (-1) (by simp) (b - l • m) m
    (by rw [Matrix.mulVec_sub, Matrix.mulVec_smul, hb, hm]; module) (by rw [hm]; module) hm0
    (by
      simp only [star_sub, star_smul, hls, dotProduct_sub, sub_dotProduct, dotProduct_smul,
        smul_dotProduct, smul_eq_mul, ← hrho]
      linear_combination -hl2 - hkey)
  have z1 : Z₁ *ᵥ m = 0 := k1 m pm (by
    simp only [star_sub, star_smul, sub_dotProduct, smul_dotProduct, am, pm]; simp)
  have z2 : Z₂ *ᵥ p = 0 := k2 p mp (by
    simp only [star_sub, star_smul, sub_dotProduct, smul_dotProduct, bp, mp]; simp)
  have hs : (Z₁ + Z₂)ᴴ = -(Z₁ + Z₂) := by rw [Matrix.conjTranspose_add, s1, s2, neg_add]
  refine ⟨Z₁ + Z₂, l, hs, ?_, ?_⟩
  · rw [hs, Matrix.mul_add, c1, c2, Matrix.neg_mul, Matrix.add_mul, neg_add_cancel]
  · rw [Matrix.sub_mulVec, hv, hxs, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add,
      e1, e2, z1, z2]
    module
end GlobalTheory.LieIwasawa
