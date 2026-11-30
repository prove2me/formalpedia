-- Prove2me | solution 1 for Section4.RealForms.NonnegativityBound.realModularForm_nonnegative_of_nonnegative_up_to_A
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:53:36.786709+00:00
-- url     : https://prove2.me/submissions/426b8c03-5cc9-41d0-845f-1dbc04094a0a

import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Definitions.hex_66.hex_03.Def_Section4_NonnegativityBound
import Theorems.hex_60.hex_45.Thm_Section4_RealForms_NonnegativityBound_A_detects_nonnegativity
import Theorems.hex_ae.hex_e1.Thm_Section4_RealForms_NonnegativityBound_coeff_add
import Theorems.hex_36.hex_ab.Thm_Section4_RealForms_NonnegativityBound_coeff_smul
import Theorems.hex_93.hex_7b.Thm_Section4_FiniteHalfspace_mem_finiteIntersection
import Theorems.hex_b1.hex_bc.Thm_Section4_FiniteHalfspace_mem_fullIntersection
import Theorems.hex_73.hex_83.Thm_Section4_FiniteHalfspace_mem_halfspace
import Theorems.hex_f8.hex_8d.Thm_Section4_RealForms_EisensteinDecomposition_coordinates_to_cuspPart
import Theorems.hex_14.hex_74.Thm_Section4_RealForms_EisensteinDecomposition_cuspPart_toRealModularForm
import Theorems.hex_47.hex_c4.Thm_Section4_RealForms_EisensteinPositivity_eisensteinCoeff_pos
import Theorems.hex_a6.hex_1b.Thm_Section4_RealForms_NormalizedRealModularForm_coeff_zero
import Theorems.hex_17.hex_00.Thm_Section4_RealForms_RealCuspForm_Coordinates_coeffContinuous_apply
import Theorems.hex_c8.hex_b5.Thm_Section4_RealForms_RealCuspForm_Coordinates_coeffLinear_apply
import Theorems.hex_26.hex_13.Thm_Section4_RealForms_RealCuspForm_Coordinates_ofForm_toForm
import Theorems.hex_7f.hex_74.Thm_Section4_RealForms_RealCuspForm_Coordinates_toForm_ofForm
import Theorems.hex_61.hex_eb.Thm_Section4_RealForms_RealCuspForm_coe_toRealModularForm
import Theorems.hex_bb.hex_31.Thm_Section4_RealForms_RealCuspForm_coeff_toRealModularForm
import Theorems.hex_9b.hex_59.Thm_Section4_RealForms_RealCuspForm_coeff_zero
attribute [local simp] Section4.FiniteHalfspace.mem_finiteIntersection
attribute [local simp] Section4.FiniteHalfspace.mem_fullIntersection
attribute [local simp] Section4.FiniteHalfspace.mem_halfspace
attribute [local simp] Section4.RealForms.EisensteinDecomposition.coordinates_to_cuspPart
attribute [local simp] Section4.RealForms.EisensteinDecomposition.cuspPart_toRealModularForm
attribute [local simp] Section4.RealForms.NormalizedRealModularForm.coeff_zero
attribute [local simp] Section4.RealForms.RealCuspForm.Coordinates.coeffContinuous_apply
attribute [local simp] Section4.RealForms.RealCuspForm.Coordinates.coeffLinear_apply
attribute [local simp] Section4.RealForms.RealCuspForm.Coordinates.ofForm_toForm
attribute [local simp] Section4.RealForms.RealCuspForm.Coordinates.toForm_ofForm
attribute [local simp] Section4.RealForms.RealCuspForm.coe_toRealModularForm
attribute [local simp] Section4.RealForms.RealCuspForm.coeff_toRealModularForm
attribute [local simp] Section4.RealForms.RealCuspForm.coeff_zero


attribute [local simp] Section4.RealForms.NonnegativityBound.coeff_add
attribute [local simp] Section4.RealForms.NonnegativityBound.coeff_smul

set_option autoImplicit false
open Set
open scoped MatrixGroups UpperHalfPlane
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.NonnegativityBound
namespace Section4.RealForms.NonnegativityBound
theorem _root_.solution (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) (f : RealModularForm (k : ℤ))
    (hinitial : ∀ n, n ≤ A k → 0 ≤ RealModularForm.coeff f n) :
    ∀ n, 0 ≤ RealModularForm.coeff f n := by
  rcases lt_trichotomy (RealModularForm.coeff f 0) 0 with hcneg | hczero | hcpos
  · exact False.elim ((not_lt_of_ge (hinitial 0 (Nat.zero_le _))) hcneg)
  · intro n
    by_contra hnnonneg
    have hnneg : RealModularForm.coeff f n < 0 := lt_of_not_ge hnnonneg
    have hnpos : 0 < n := by
      by_contra hn0
      have : n = 0 := Nat.eq_zero_of_not_pos hn0
      subst n
      exact (not_lt_of_ge hczero.ge) hnneg
    let en : ℝ := EisensteinDecomposition.eisensteinCoeff k hkpos hk4 n
    let an : ℝ := RealModularForm.coeff f n
    let t : ℝ := (en + 1) / (-an)
    have henpos : 0 < en :=
      EisensteinPositivity.eisensteinCoeff_pos k hkpos hk4 n hnpos
    have hanneg : an < 0 := hnneg
    have hdenpos : 0 < -an := neg_pos.mpr hanneg
    have htpos : 0 < t := by
      exact div_pos (by positivity) hdenpos
    let F : NormalizedRealModularForm (k : ℤ) := by
      refine ⟨EisensteinDecomposition.eisenstein k hkpos hk4 + t • f, ?_⟩
      rw [coeff_add, coeff_smul,
        EisensteinDecomposition.eisenstein_coeff_zero, hczero]
      ring
    have hFcoeff (m : ℕ) :
        NormalizedRealModularForm.coeff F m =
          EisensteinDecomposition.eisensteinCoeff k hkpos hk4 m +
            t * RealModularForm.coeff f m := by
      change RealModularForm.coeff
        (EisensteinDecomposition.eisenstein k hkpos hk4 + t • f) m = _
      rw [coeff_add, coeff_smul]
      rfl
    have hFinitial : ∀ m, 1 ≤ m → m ≤ A k →
        0 ≤ NormalizedRealModularForm.coeff F m := by
      intro m hmpos hmA
      rw [hFcoeff]
      exact add_nonneg
        (EisensteinPositivity.eisensteinCoeff_pos k hkpos hk4 m hmpos).le
        (mul_nonneg htpos.le (hinitial m hmA))
    have hFall := A_detects_nonnegativity k hkpos hk4 F hFinitial
    have hscale : en + t * an = -1 := by
      dsimp [t]
      rw [div_eq_mul_inv]
      have hnegcancel : (-an)⁻¹ * an = -1 := by
        rw [inv_neg, neg_mul, inv_mul_cancel₀ (ne_of_lt hanneg)]
      calc
        en + (en + 1) * (-an)⁻¹ * an =
            en + (en + 1) * ((-an)⁻¹ * an) := by ring
        _ = -1 := by rw [hnegcancel]; ring
    have hFnneg : NormalizedRealModularForm.coeff F n < 0 := by
      rw [hFcoeff]
      change en + t * an < 0
      rw [hscale]
      norm_num
    exact (not_lt_of_ge (hFall n)) hFnneg
  · let c : ℝ := RealModularForm.coeff f 0
    let F : NormalizedRealModularForm (k : ℤ) := by
      refine ⟨c⁻¹ • f, ?_⟩
      rw [coeff_smul]
      change c⁻¹ * c = 1
      exact inv_mul_cancel₀ (ne_of_gt hcpos)
    have hFcoeff (n : ℕ) :
        NormalizedRealModularForm.coeff F n = c⁻¹ * RealModularForm.coeff f n := by
      change RealModularForm.coeff (c⁻¹ • f) n = _
      rw [coeff_smul]
    have hFinitial : ∀ n, 1 ≤ n → n ≤ A k →
        0 ≤ NormalizedRealModularForm.coeff F n := by
      intro n _ hnA
      rw [hFcoeff]
      exact mul_nonneg (inv_pos.mpr hcpos).le (hinitial n hnA)
    have hFall := A_detects_nonnegativity k hkpos hk4 F hFinitial
    intro n
    have hprod := hFall n
    rw [hFcoeff] at hprod
    exact nonneg_of_mul_nonneg_right hprod (inv_pos.mpr hcpos)
end Section4.RealForms.NonnegativityBound
