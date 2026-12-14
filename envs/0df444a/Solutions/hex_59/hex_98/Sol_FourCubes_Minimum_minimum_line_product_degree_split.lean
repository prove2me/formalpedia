-- Prove2me | solution 1 for FourCubes.Minimum.minimum_line_product_degree_split
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:34:00.254165+00:00
-- url     : https://prove2.me/submissions/a53206f3-b029-4ad6-b821-403f0d9097d5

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








































/-- Splitting a line degree forces exactly one factor to have U-degree
one. If neither factor has degree zero, the constant factor has a
positive e-weight. -/
theorem _root_.solution {d e : Fin 7 → ℕ}
    (hU : (d+e) 6 = 1) (hd : d ≠ 0) (he : e ≠ 0) :
    (d 6 = 0 ∧ e 6 = 1 ∧ ∃ k : Fin 6, 0 < d ⟨k.val, by omega⟩) ∨
      (e 6 = 0 ∧ d 6 = 1 ∧ ∃ k : Fin 6, 0 < e ⟨k.val, by omega⟩) := by
  have positive (v : Fin 7 → ℕ) (hv : v ≠ 0) (hzero : v 6 = 0) :
      ∃ k : Fin 6, 0 < v ⟨k.val, by omega⟩ := by
    by_contra h
    apply hv
    funext k
    change v k = 0
    by_cases hk : k.val < 6
    · have hnot : ¬0 < v k := by
        intro hh
        exact h ⟨⟨k.val, hk⟩, hh⟩
      omega
    · have heq : k = 6 := Fin.ext (by omega)
      rwa [heq]
  change d 6 + e 6 = 1 at hU
  by_cases hz : d 6 = 0
  · exact Or.inl ⟨hz, by omega, positive d hd hz⟩
  · exact Or.inr ⟨by omega, by omega, positive e he (by omega)⟩
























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
