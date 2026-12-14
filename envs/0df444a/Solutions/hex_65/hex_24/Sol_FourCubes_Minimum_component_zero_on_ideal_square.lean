-- Prove2me | solution 1 for FourCubes.Minimum.component_zero_on_ideal_square
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:31:32.988887+00:00
-- url     : https://prove2.me/submissions/ec9339c8-66cc-4dd4-83ad-db69e7a1a731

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

/-- Extend vanishing on homogeneous products to the entire ideal square.
The finite decomposition is needed only for members of the origin ideal. -/
theorem _root_.solution
    (I : Ideal A) (project : Γ → A →ₗ[K] A) (degree : Γ)
    (hdecompose : ∀ a ∈ I, ∃ support : Finset Γ,
      (∑ d ∈ support, project d a) = a ∧ ∀ d ∈ support, project d a ∈ I)
    (hwrong : ∀ d e a b, d + e ≠ degree →
      project degree (project d a * project e b) = 0)
    (hmatch : ∀ d e a b, d + e = degree → project d a ∈ I → project e b ∈ I →
      project d a * project e b = 0)
    {x : A} (hx : x ∈ I ^ 2) : project degree x = 0 := by
  rw [pow_two] at hx
  refine Submodule.mul_induction_on hx ?_ (fun a b ha hb => by rw [map_add, ha, hb, add_zero])
  intro a ha b hb
  obtain ⟨s, hs, hsa⟩ := hdecompose a ha
  obtain ⟨t, ht, htb⟩ := hdecompose b hb
  calc
    project degree (a*b) =
        ∑ d ∈ s, ∑ e ∈ t, project degree (project d a * project e b) := by
      conv_lhs => rw [← hs, ← ht]
      simp_rw [Finset.sum_mul, Finset.mul_sum, map_sum]
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro d hd
      apply Finset.sum_eq_zero
      intro e he
      by_cases h : d + e = degree
      · rw [hmatch d e a b h (hsa d hd) (htb e he), map_zero]
      · exact hwrong d e a b h



end GradedSquare



open MvPolynomial

































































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
