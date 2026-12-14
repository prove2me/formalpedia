-- Prove2me | solution 1 for FourCubes.Minimum.minimum_origin_decomposes
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:34:20.074717+00:00
-- url     : https://prove2.me/submissions/c9467d58-b205-4e29-9d56-51c661b8d4b4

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

/-- Taking a homogeneous component cannot introduce a constant term. -/
private theorem minimum_component_preserves_origin {K : Type*} [Field K]
    (d : Fin 7 → ℕ) (p : MvPolynomial TestVariable K)
    (hp : constantCoeff p = 0) :
    constantCoeff (weightedHomogeneousComponent minimumVariableWeight d p) = 0 := by
  rw [constantCoeff_eq] at *
  simp [coeff_weightedHomogeneousComponent, hp]































































section Augmentation

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]









end Augmentation

section Intersection

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
    (ω : K) (includePoly : MvPolynomial TestVariable K →ₐ[K] F)

local notation "R₀" => minimumIntersection ω includePoly



/-- Once componentwise closure of the intersection is available, the
ambient finite decomposition restricts to the intersection's origin ideal. -/
theorem _root_.solution
    (hclosed : ∀ (d : Fin 7 → ℕ) (p : R₀),
      weightedHomogeneousComponent minimumVariableWeight d (p : MvPolynomial TestVariable K) ∈ R₀)
    (p : R₀) (hp : p ∈ minimumOriginIdeal ω includePoly) :
    ∃ support : Finset (Fin 7 → ℕ),
      (∑ d ∈ support, (⟨weightedHomogeneousComponent minimumVariableWeight d
        (p : MvPolynomial TestVariable K), hclosed d p⟩ : R₀)) = p ∧
      ∀ d ∈ support, (⟨weightedHomogeneousComponent minimumVariableWeight d
        (p : MvPolynomial TestVariable K), hclosed d p⟩ : R₀) ∈ minimumOriginIdeal ω includePoly := by
  classical
  have hfinite := weightedHomogeneousComponent_finsupp
    (w := minimumVariableWeight) (φ := (p : MvPolynomial TestVariable K))
  refine ⟨hfinite.toFinset, ?_, ?_⟩
  · apply Subtype.ext
    have hsum := sum_weightedHomogeneousComponent minimumVariableWeight
      (φ := (p : MvPolynomial TestVariable K))
    rw [finsum_eq_sum _ hfinite] at hsum
    change (Subalgebra.val R₀) (∑ d ∈ hfinite.toFinset,
      (⟨weightedHomogeneousComponent minimumVariableWeight d
        (p : MvPolynomial TestVariable K), hclosed d p⟩ : R₀)) = _
    rw [map_sum]
    exact hsum
  · intro d _
    change constantCoeff (p : MvPolynomial TestVariable K) = 0 at hp
    change constantCoeff (weightedHomogeneousComponent minimumVariableWeight d
      (p : MvPolynomial TestVariable K)) = 0
    exact minimum_component_preserves_origin d (p : MvPolynomial TestVariable K) hp


































end Intersection
end FourCubes.Minimum

end
