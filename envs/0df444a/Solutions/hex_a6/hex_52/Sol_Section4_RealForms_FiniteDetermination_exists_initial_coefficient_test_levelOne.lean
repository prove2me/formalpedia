-- Prove2me | solution 1 for Section4.RealForms.FiniteDetermination.exists_initial_coefficient_test_levelOne
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:35:31.907795+00:00
-- url     : https://prove2.me/submissions/8335984e-3c3c-45ff-be49-5f051825328b

import Definitions.hex_86.hex_3e.Def_Section4_EisensteinDomination
import Definitions.hex_20.hex_c3.Def_Section4_RealCuspSignChange
import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
import Theorems.hex_cf.hex_a5.Thm_Section4_RealForms_FiniteDetermination_cuspCoordinates_mem_coefficientHalfspace_iff
import Theorems.hex_3e.hex_e4.Thm_Section4_RealForms_FiniteDetermination_cuspCoordinates_mem_nonnegativeCoordinates_iff
import Theorems.hex_f1.hex_74.Thm_Section4_FiniteHalfspace_exists_initialSegment_reduction
import Theorems.hex_93.hex_7b.Thm_Section4_FiniteHalfspace_mem_finiteIntersection
import Theorems.hex_b1.hex_bc.Thm_Section4_FiniteHalfspace_mem_fullIntersection
import Theorems.hex_73.hex_83.Thm_Section4_FiniteHalfspace_mem_halfspace
import Theorems.hex_f8.hex_8d.Thm_Section4_RealForms_EisensteinDecomposition_coordinates_to_cuspPart
import Theorems.hex_14.hex_74.Thm_Section4_RealForms_EisensteinDecomposition_cuspPart_toRealModularForm
import Theorems.hex_af.hex_45.Thm_Section4_RealForms_EisensteinDomination_eventuallyContainsClosedBalls
import Theorems.hex_a6.hex_1b.Thm_Section4_RealForms_NormalizedRealModularForm_coeff_zero
import Theorems.hex_17.hex_00.Thm_Section4_RealForms_RealCuspForm_Coordinates_coeffContinuous_apply
import Theorems.hex_c8.hex_b5.Thm_Section4_RealForms_RealCuspForm_Coordinates_coeffLinear_apply
import Theorems.hex_08.hex_93.Thm_Section4_RealForms_RealCuspForm_Coordinates_detects_nonzero_direction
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


section
open Metric Set
open scoped MatrixGroups UpperHalfPlane Topology
namespace Section4.RealForms
namespace FiniteDetermination
private theorem detects (k : ℕ) (hkpos : 0 < k) :
    ∀ v : RealCuspForm.Coordinates.Space (k : ℤ), v ≠ 0 →
      ∃ n : ℕ, RealCuspForm.Coordinates.coeffContinuous n v < 0 := by
  have hkz : (0 : ℤ) < (k : ℤ) := by exact_mod_cast hkpos
  exact RealCuspForm.Coordinates.detects_nonzero_direction hkz
end FiniteDetermination
end Section4.RealForms
end

set_option autoImplicit false
open Metric Set
open scoped MatrixGroups UpperHalfPlane Topology
open Section4 Section4.RealForms
open Section4.RealForms.FiniteDetermination
namespace Section4.RealForms.FiniteDetermination
theorem _root_.solution (k : ℕ) (hkpos : 0 < k)
    (hk4 : k % 4 = 0) :
    ∃ N : ℕ, ∀ f : NormalizedRealModularForm (k : ℤ),
      ((∀ n, 1 ≤ n → n ≤ N → 0 ≤ NormalizedRealModularForm.coeff f n) ↔
        ∀ n, 0 ≤ NormalizedRealModularForm.coeff f n) := by
  let e := EisensteinDecomposition.eisensteinCoeff k hkpos hk4
  let b := RealCuspForm.Coordinates.coeffContinuous (k := (k : ℤ))
  obtain ⟨N, _, hNfull⟩ := FiniteHalfspace.exists_initialSegment_reduction e b
    (detects k hkpos)
    (EisensteinDomination.eventuallyContainsClosedBalls k hkpos hk4)
  refine ⟨N, ?_⟩
  intro f
  constructor
  · intro hinitial
    apply (cuspCoordinates_mem_nonnegativeCoordinates_iff k hkpos hk4 f).mp
    change EisensteinDecomposition.cuspCoordinates k hkpos hk4 f ∈
      FiniteHalfspace.fullIntersection e b
    rw [← hNfull]
    intro n hn
    change EisensteinDecomposition.cuspCoordinates k hkpos hk4 f ∈
      coefficientHalfspace k hkpos hk4 n
    rw [cuspCoordinates_mem_coefficientHalfspace_iff]
    by_cases hn0 : n = 0
    · subst n
      simp
    · exact hinitial n (Nat.one_le_iff_ne_zero.mpr hn0)
        (Nat.le_of_lt (Finset.mem_range.mp hn))
  · intro hall n _ _
    exact hall n
end Section4.RealForms.FiniteDetermination
