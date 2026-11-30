-- Prove2me | solution 1 for Section4.RealForms.NonnegativityBound.normalized_coeff_nonneg_of_lt_twelve
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T09:43:17.982931+00:00
-- url     : https://prove2.me/submissions/923c951d-861c-4468-85d2-74494521ff05

import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
import Mathlib.NumberTheory.ModularForms.LevelOne.GradedRing
import Definitions.hex_66.hex_03.Def_Section4_NonnegativityBound
import Theorems.hex_ae.hex_e1.Thm_Section4_RealForms_NonnegativityBound_coeff_add
import Theorems.hex_36.hex_ab.Thm_Section4_RealForms_NonnegativityBound_coeff_smul
import Theorems.hex_93.hex_7b.Thm_Section4_FiniteHalfspace_mem_finiteIntersection
import Theorems.hex_b1.hex_bc.Thm_Section4_FiniteHalfspace_mem_fullIntersection
import Theorems.hex_73.hex_83.Thm_Section4_FiniteHalfspace_mem_halfspace
import Theorems.hex_32.hex_79.Thm_Section4_RealForms_EisensteinDecomposition_coeff_eq_eisenstein_add_coordinate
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
import Theorems.hex_75.hex_54.Thm_Section4_RealForms_RealCuspForm_ext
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
    (hk4 : k % 4 = 0) (hk12 : k < 12)
    (f : NormalizedRealModularForm (k : ℤ)) (n : ℕ) :
    0 ≤ NormalizedRealModularForm.coeff f n := by
  have hkz12 : (k : ℤ) < 12 := by exact_mod_cast hk12
  have hcuspComplex :
      (EisensteinDecomposition.cuspPart k hkpos hk4 f : CuspForm 𝒮ℒ (k : ℤ)) = 0 :=
    (rank_zero_iff_forall_zero.mp
      (CuspForm.rank_eq_zero_of_weight_lt_twelve hkz12)) _
  have hcusp : EisensteinDecomposition.cuspPart k hkpos hk4 f = 0 := by
    apply Subtype.ext
    exact hcuspComplex
  have hcoord : EisensteinDecomposition.cuspCoordinates k hkpos hk4 f = 0 := by
    apply (RealCuspForm.Coordinates.toForm (k : ℤ)).injective
    rw [EisensteinDecomposition.coordinates_to_cuspPart, hcusp, map_zero]
  rw [EisensteinDecomposition.coeff_eq_eisenstein_add_coordinate, hcoord, map_zero,
    add_zero]
  by_cases hn0 : n = 0
  · subst n
    change 0 ≤ RealModularForm.coeff
      (EisensteinDecomposition.eisenstein k hkpos hk4) 0
    simp
  · exact (EisensteinPositivity.eisensteinCoeff_pos k hkpos hk4 n
      (Nat.pos_of_ne_zero hn0)).le
end Section4.RealForms.NonnegativityBound
