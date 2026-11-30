-- Prove2me | solution 1 for NonnegativeModularForms.exists_optimal_nonnegativity_cutoff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T10:23:12.576594+00:00
-- url     : https://prove2.me/submissions/710a7c4d-dd68-4449-9b70-ad9ec0ef99c4

import Definitions.hex_16.hex_4e.Def_Section4
import Definitions.hex_75.hex_7d.Def_NonnegativityCutoffs_Solution
import Theorems.hex_93.hex_7b.Thm_Section4_FiniteHalfspace_mem_finiteIntersection
import Theorems.hex_b1.hex_bc.Thm_Section4_FiniteHalfspace_mem_fullIntersection
import Theorems.hex_73.hex_83.Thm_Section4_FiniteHalfspace_mem_halfspace
import Theorems.hex_f8.hex_8d.Thm_Section4_RealForms_EisensteinDecomposition_coordinates_to_cuspPart
import Theorems.hex_14.hex_74.Thm_Section4_RealForms_EisensteinDecomposition_cuspPart_toRealModularForm
import Theorems.hex_0a.hex_fe.Thm_Section4_RealForms_NonnegativityBound_A_isGreatest_firstNegativeIndices_of_twelve_le
import Theorems.hex_42.hex_2b.Thm_Section4_RealForms_NonnegativityBound_A_pos
import Theorems.hex_ae.hex_e1.Thm_Section4_RealForms_NonnegativityBound_coeff_add
import Theorems.hex_36.hex_ab.Thm_Section4_RealForms_NonnegativityBound_coeff_smul
import Theorems.hex_9d.hex_27.Thm_Section4_RealForms_NonnegativityBound_firstNegativeAt_le_A
import Theorems.hex_67.hex_f8.Thm_Section4_RealForms_NonnegativityBound_realModularForm_nonnegative_of_nonnegative_up_to_A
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
attribute [local simp] Section4.RealForms.NonnegativityBound.coeff_add
attribute [local simp] Section4.RealForms.NonnegativityBound.coeff_smul
attribute [local simp] Section4.RealForms.NormalizedRealModularForm.coeff_zero
attribute [local simp] Section4.RealForms.RealCuspForm.Coordinates.coeffContinuous_apply
attribute [local simp] Section4.RealForms.RealCuspForm.Coordinates.coeffLinear_apply
attribute [local simp] Section4.RealForms.RealCuspForm.Coordinates.ofForm_toForm
attribute [local simp] Section4.RealForms.RealCuspForm.Coordinates.toForm_ofForm
attribute [local simp] Section4.RealForms.RealCuspForm.coe_toRealModularForm
attribute [local simp] Section4.RealForms.RealCuspForm.coeff_toRealModularForm
attribute [local simp] Section4.RealForms.RealCuspForm.coeff_zero



set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane
open UpperHalfPlane
open Section4.RealForms
namespace NonnegativeModularForms
theorem _root_.solution
    (k : ℕ) (hk12 : 12 ≤ k) (hk4 : k % 4 = 0) :
    ∃ A : ℕ, 0 < A ∧
      (∀ f : ModularForm 𝒮ℒ (k : ℤ),
        (∀ n : ℕ, ((qExpansion 1 (f : ℍ → ℂ)).coeff n).im = 0) →
        (∀ n : ℕ, n ≤ A → 0 ≤ ((qExpansion 1 (f : ℍ → ℂ)).coeff n).re) →
        ∀ n : ℕ, 0 ≤ ((qExpansion 1 (f : ℍ → ℂ)).coeff n).re) ∧
      (∃ f : ModularForm 𝒮ℒ (k : ℤ),
        (∀ n : ℕ, ((qExpansion 1 (f : ℍ → ℂ)).coeff n).im = 0) ∧
        ((qExpansion 1 (f : ℍ → ℂ)).coeff A).re < 0 ∧
        ∀ m : ℕ, m < A → 0 ≤ ((qExpansion 1 (f : ℍ → ℂ)).coeff m).re) ∧
      ∀ n : ℕ,
        (∃ f : ModularForm 𝒮ℒ (k : ℤ),
          (∀ m : ℕ, ((qExpansion 1 (f : ℍ → ℂ)).coeff m).im = 0) ∧
          ((qExpansion 1 (f : ℍ → ℂ)).coeff n).re < 0 ∧
          ∀ m : ℕ, m < n → 0 ≤ ((qExpansion 1 (f : ℍ → ℂ)).coeff m).re) →
        n ≤ A := by
  have hkpos : 0 < k := by omega
  let A := NonnegativityBound.A k
  refine ⟨A, ?_, ?_, ?_, ?_⟩
  · simpa [A] using NonnegativityBound.A_pos k
  · intro f hreal hinitial n
    let rf : RealModularForm (k : ℤ) := ⟨f, hreal⟩
    have hinitial' : ∀ m, m ≤ NonnegativityBound.A k →
        0 ≤ RealModularForm.coeff rf m := by
      intro m hm
      simpa [rf, RealModularForm.coeff, realQCoeffAt] using
        hinitial m (by simpa [A] using hm)
    have hall := NonnegativityBound.realModularForm_nonnegative_of_nonnegative_up_to_A
      k hkpos hk4 rf hinitial'
    simpa [rf, RealModularForm.coeff, realQCoeffAt] using hall n
  · have hgreatest :=
      NonnegativityBound.A_isGreatest_firstNegativeIndices_of_twelve_le
        k hkpos hk4 hk12
    rcases hgreatest.1 with ⟨rf, hfirst⟩
    refine ⟨rf.1, rf.property, ?_, ?_⟩
    · simpa [A, NonnegativityBound.FirstNegativeAt, RealModularForm.coeff,
        realQCoeffAt] using hfirst.1
    · intro m hm
      simpa [RealModularForm.coeff, realQCoeffAt] using
        hfirst.2 m (by simpa [A] using hm)
  · intro n hn
    rcases hn with ⟨f, hreal, hnegative, hprevious⟩
    let rf : RealModularForm (k : ℤ) := ⟨f, hreal⟩
    have hfirst : NonnegativityBound.FirstNegativeAt rf n := by
      constructor
      · simpa [rf, RealModularForm.coeff, realQCoeffAt] using hnegative
      · intro m hm
        simpa [rf, RealModularForm.coeff, realQCoeffAt] using hprevious m hm
    have hle := NonnegativityBound.firstNegativeAt_le_A k hkpos hk4 hfirst
    simpa [A] using hle
end NonnegativeModularForms
