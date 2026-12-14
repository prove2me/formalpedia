-- Prove2me | solution 1 for FourCubes.Minimum.minimum_shifted_slice_fixes_intersection
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:34:58.579381+00:00
-- url     : https://prove2.me/submissions/9a101360-6022-4d02-b53c-de7cbf886d5a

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













































/-- The shifted slice fixes the entire intersection. This follows by
checking the polynomial generators and cancelling a nonzero denominator
in the polynomial fraction certificate. -/
theorem _root_.solution {K F : Type*} [Field K] [Field F] [Algebra K F]
    (ω : K) (includePoly : MvPolynomial TestVariable K →ₐ[K] F)
    (hinj : Function.Injective includePoly) {p : MvPolynomial TestVariable K}
    (hp : p ∈ minimumIntersection ω includePoly) :
    minimumShiftedSliceMap ω includePoly p = includePoly p := by
  let slice := minimumShiftedSliceMap ω includePoly
  have hgen (q : MvPolynomial TestVariable K) (hq : q ∈ minimumPolynomialGenerators ω) :
      slice q = includePoly q := by
    rcases hq with ⟨j, rfl⟩ | ⟨k, rfl⟩
    · simp [slice, minimumShiftedSliceMap]
    · rw [minimumShiftedNumerator_image ω includePoly hinj k]
      simp [slice, minimumShiftedSliceMap, minimumShiftedNumerator]
  have hfix (q : MvPolynomial TestVariable K) (hq : q ∈ Algebra.adjoin K (minimumPolynomialGenerators ω)) :
      slice q = includePoly q := by
    induction hq using Algebra.adjoin_induction with
    | mem q hq => exact hgen q hq
    | algebraMap r => rw [slice.commutes, includePoly.commutes]
    | add a b ha hb ihA ihB => simp only [map_add, ihA, ihB]
    | mul a b ha hb ihA ihB => simp only [map_mul, ihA, ihB]
  obtain ⟨a, b, ha, hb, hbne, hab⟩ := minimum_intersection_fraction_certificate ω includePoly hinj hp
  have hslice := congrArg slice hab
  have horig := congrArg includePoly hab
  simp only [map_mul, hfix a ha, hfix b hb] at hslice
  simp only [map_mul] at horig
  exact mul_right_cancel₀ ((map_ne_zero_iff includePoly hinj).mpr hbne) (hslice.trans horig.symm)



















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
