-- Prove2me | solution 1 for Section4.RealForms.EisensteinDomination.eventually_radius_mul_basisAbsSum_le_eisensteinCoeff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:59:40.851958+00:00
-- url     : https://prove2.me/submissions/baf10677-7075-4575-88a6-14ee00ad879f

import Definitions.hex_2a.hex_10.Def_Section4_EisensteinPositivity
import Definitions.hex_8a.hex_7c.Def_Section4_FiniteHalfspace
import Mathlib.NumberTheory.ModularForms.Bounds
import Definitions.hex_86.hex_3e.Def_Section4_EisensteinDomination
import Theorems.hex_ac.hex_5f.Thm_Section4_RealForms_EisensteinDomination_basisAbsSum_nonneg
import Theorems.hex_f6.hex_b3.Thm_Section4_RealForms_EisensteinDomination_basisAbsSum_isLittleO_eisensteinPower
import Theorems.hex_93.hex_7b.Thm_Section4_FiniteHalfspace_mem_finiteIntersection
import Theorems.hex_b1.hex_bc.Thm_Section4_FiniteHalfspace_mem_fullIntersection
import Theorems.hex_73.hex_83.Thm_Section4_FiniteHalfspace_mem_halfspace
import Theorems.hex_f8.hex_8d.Thm_Section4_RealForms_EisensteinDecomposition_coordinates_to_cuspPart
import Theorems.hex_14.hex_74.Thm_Section4_RealForms_EisensteinDecomposition_cuspPart_toRealModularForm
import Theorems.hex_53.hex_1d.Thm_Section4_RealForms_EisensteinPositivity_eisensteinScale_pos
import Theorems.hex_4d.hex_e4.Thm_Section4_RealForms_EisensteinPositivity_scale_mul_pow_le_eisensteinCoeff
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



set_option autoImplicit false
open Filter Metric Set Asymptotics
open scoped MatrixGroups UpperHalfPlane Topology
open Section4 Section4.RealForms
open UpperHalfPlane
open Section4.RealForms.EisensteinDomination
namespace Section4.RealForms.EisensteinDomination
theorem _root_.solution (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) (R : ℝ) (hR : 0 ≤ R) :
    ∀ᶠ n in atTop,
      R * basisAbsSum k n ≤ EisensteinDecomposition.eisensteinCoeff k hkpos hk4 n := by
  have hsmall :=
    ((basisAbsSum_isLittleO_eisensteinPower k hkpos hk4).const_mul_left R).def
      (EisensteinPositivity.eisensteinScale_pos k hkpos hk4)
  filter_upwards [hsmall, eventually_gt_atTop 0] with n hn hnpos
  have hleft : 0 ≤ R * basisAbsSum k n :=
    mul_nonneg hR (basisAbsSum_nonneg k n)
  have hpower : 0 ≤ (n : ℝ) ^ (k - 1) := by positivity
  have hcomparison :
      R * basisAbsSum k n ≤
        EisensteinPositivity.eisensteinScale k * (n : ℝ) ^ (k - 1) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hleft, abs_of_nonneg hpower] using hn
  exact hcomparison.trans
    (EisensteinPositivity.scale_mul_pow_le_eisensteinCoeff k hkpos hk4 n hnpos)
end Section4.RealForms.EisensteinDomination
