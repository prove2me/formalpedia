-- Prove2me | solution 1 for Section4.RealForms.FiniteDetermination.exists_bounded_finite_convex_polytope
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:35:31.150593+00:00
-- url     : https://prove2.me/submissions/c1511936-9cf5-4e45-978e-492d1c2a5171

import Definitions.hex_86.hex_3e.Def_Section4_EisensteinDomination
import Definitions.hex_20.hex_c3.Def_Section4_RealCuspSignChange
import Definitions.hex_f4.hex_a0.Def_Section4_FiniteDetermination
import Theorems.hex_ae.hex_54.Thm_Section4_RealForms_FiniteDetermination_mem_coefficientHalfspace_zero
import Theorems.hex_f4.hex_29.Thm_Section4_RealForms_FiniteDetermination_isBounded_nonnegativeCoordinates
import Theorems.hex_52.hex_8a.Thm_Section4_RealForms_FiniteDetermination_isCompact_nonnegativeCoordinates
import Theorems.hex_d1.hex_1c.Thm_Section4_FiniteHalfspace_convex_finiteIntersection
import Theorems.hex_18.hex_f1.Thm_Section4_FiniteHalfspace_exists_finite_reduction
import Theorems.hex_49.hex_12.Thm_Section4_FiniteHalfspace_fullIntersection_subset_finiteIntersection
import Theorems.hex_af.hex_45.Thm_Section4_RealForms_EisensteinDomination_eventuallyContainsClosedBalls
import Theorems.hex_08.hex_93.Thm_Section4_RealForms_RealCuspForm_Coordinates_detects_nonzero_direction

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
    ∃ A : Finset ℕ,
      (∀ n ∈ A, 0 < n) ∧
      Bornology.IsBounded (finiteNonnegativeCoordinates k hkpos hk4 A) ∧
      IsCompact (finiteNonnegativeCoordinates k hkpos hk4 A) ∧
      Convex ℝ (finiteNonnegativeCoordinates k hkpos hk4 A) ∧
      finiteNonnegativeCoordinates k hkpos hk4 A =
        nonnegativeCoordinates k hkpos hk4 := by
  let e := EisensteinDecomposition.eisensteinCoeff k hkpos hk4
  let b := RealCuspForm.Coordinates.coeffContinuous (k := (k : ℤ))
  obtain ⟨I, _, hIfull⟩ := FiniteHalfspace.exists_finite_reduction e b
    (detects k hkpos)
    (EisensteinDomination.eventuallyContainsClosedBalls k hkpos hk4)
  let A : Finset ℕ := I.erase 0
  have hApos : ∀ n ∈ A, 0 < n := by
    intro n hn
    exact Nat.pos_of_ne_zero (Finset.ne_of_mem_erase hn)
  have hAfull : FiniteHalfspace.finiteIntersection e b A =
      FiniteHalfspace.fullIntersection e b := by
    apply Set.Subset.antisymm
    · intro v hv
      rw [← hIfull]
      intro n hnI
      by_cases hn0 : n = 0
      · subst n
        exact mem_coefficientHalfspace_zero k hkpos hk4 v
      · exact hv n (Finset.mem_erase.mpr ⟨hn0, hnI⟩)
    · exact FiniteHalfspace.fullIntersection_subset_finiteIntersection e b A
  have hbounded : Bornology.IsBounded (FiniteHalfspace.finiteIntersection e b A) := by
    rw [hAfull]
    exact isBounded_nonnegativeCoordinates k hkpos hk4
  have hcompact : IsCompact (FiniteHalfspace.finiteIntersection e b A) := by
    rw [hAfull]
    exact isCompact_nonnegativeCoordinates k hkpos hk4
  have hconvex : Convex ℝ (FiniteHalfspace.finiteIntersection e b A) :=
    FiniteHalfspace.convex_finiteIntersection e b A
  exact ⟨A, hApos, hbounded, hcompact, hconvex, hAfull⟩
end Section4.RealForms.FiniteDetermination
