-- Prove2me | solution 1 for FourCubes.Minimum.minimum_linearNumerator_eq_sum
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:34:17.804921+00:00
-- url     : https://prove2.me/submissions/394e6f55-af8d-48c3-b504-8206c4f2356c

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.PiLex
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_f4.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumCotangent
import Definitions.hex_a8.hex_87.Def_FourCubesMinimum_FourCubes_MinimumIntersection
import Definitions.hex_9c.hex_5d.Def_FourCubesMinimum_FourCubes_MinimumGradedSquare

set_option autoImplicit false


section

namespace FourCubes.Minimum

section GradedSquare

variable {K A Γ : Type*} [Field K] [CommRing A] [Algebra K A] [AddMonoid Γ]





end GradedSquare



open MvPolynomial


























































private theorem minimum_baseLinearValue_eq_sum {K : Type*} [Field K]
    (ω : K) (coeff : Fin 3 → K) (i : Fin 6) :
    minimumBaseLinearValue ω coeff i =
      ∑ k : Fin 3, coeff k * basePointCoordinate ω i k := by
  simp [Fin.sum_univ_succ, minimumBaseLinearValue, basePointCoordinate]
  ring

/-- The original common-denominator numerator is the same linear
combination of the three shifted numerators. -/
theorem _root_.solution {K : Type*} [Field K]
    (ω : K) (coeff : Fin 3 → K) :
    linearNumerator coeff (minimumBaseLinearValue ω coeff) =
      ∑ k : Fin 3, C (coeff k) * minimumShiftedNumerator ω k := by
  classical
  simp only [linearNumerator, minimumShiftedNumerator, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin 3))) (t := (Finset.univ : Finset (Fin 6)))]
    apply Finset.sum_congr rfl
    intro j _
    rw [minimum_baseLinearValue_eq_sum, map_sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by rw [map_mul]; ring




section Augmentation

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]









end Augmentation

section Intersection

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
    (ω : K) (includePoly : MvPolynomial TestVariable K →ₐ[K] F)

local notation "R₀" => minimumIntersection ω includePoly






































end Intersection
end FourCubes.Minimum

end
