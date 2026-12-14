-- Prove2me | solution 1 for FourCubes.Minimum.minimum_canonical_inverse_requires_eleven_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T23:05:51.365982+00:00
-- url     : https://prove2.me/submissions/b09b808b-310d-4621-b2e8-6f9d7bbb614d

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Int
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.PiLex
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_95.hex_8a.Def_FourCubesMinimum_FourCubes_CommonFactor
import Definitions.hex_f4.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumCotangent
import Definitions.hex_af.hex_8a.Def_FourCubesMinimum_FourCubes_Ordered
import Definitions.hex_04.hex_ee.Def_FourCubesMinimum_FourCubes_EisensteinNorm
import Definitions.hex_a8.hex_87.Def_FourCubesMinimum_FourCubes_MinimumIntersection
import Definitions.hex_9c.hex_5d.Def_FourCubesMinimum_FourCubes_MinimumGradedSquare
import Definitions.hex_03.hex_4f.Def_FourCubesMinimum_FourCubes_MinimumArithmetic
import Definitions.hex_6d.hex_d5.Def_FourCubesMinimum_FourCubes_MinimumGcdTable
import Definitions.hex_35.hex_bf.Def_FourCubesMinimum_FourCubes_MinimumTestFamily
import Definitions.hex_76.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumTestFunctionField
import Theorems.hex_a4.hex_70.Thm_FourCubes_Minimum_minimum_table_requires_eleven_coordinates

set_option autoImplicit false


section

namespace FourCubes.Minimum

open MvPolynomial













/-- Apply the §3 cotangent bound directly to a polynomial inverse of the
actual gcd table whose coordinates lie in the field of that table. -/
theorem _root_.solution
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (f : p2m_FourCubes_MinimumTestFunctionField_E →+* K) (hf : Function.Injective f)
    (inc : MvPolynomial TestVariable K →ₐ[K] F) (hinc : Function.Injective inc)
    {n : ℕ} (inverse : Fin n → MvPolynomial TestVariable K)
    (hfield : ∀ i, inc (inverse i) ∈ IntermediateField.adjoin K
      (Set.range (inc ∘ minimumTestCanonicalGcd f)))
    (hfactor : ∀ r, ∃ P : MvPolynomial (Fin n) K,
      minimumTestCanonicalGcd f r = MvPolynomial.aeval inverse P) : 11 ≤ n := by
  let ω := f QuadraticAlgebra.omega
  have hω : ω^2 + ω + 1 = 0 := by
    simpa only [ω, map_pow, map_add, map_one, map_zero] using
      congrArg f (show (QuadraticAlgebra.omega : p2m_FourCubes_MinimumTestFunctionField_E)^2 + QuadraticAlgebra.omega + 1 = 0 by decide)
  let integral (v : Eisenstein ℤ) : p2m_FourCubes_MinimumTestFunctionField_E := ⟨v.re,v.im⟩
  have hint : Function.Injective integral := by
    intro u v huv
    cases u
    cases v
    simp only [integral, QuadraticAlgebra.mk.injEq] at huv
    simp only [Eisenstein.mk.injEq]
    exact huv
  have hbase : Function.Injective (eisensteinValue ω) := by
    have he (v : Eisenstein ℤ) : eisensteinValue ω v = f (integral v) := by
      have hv : (v.re : p2m_FourCubes_MinimumTestFunctionField_E) + (v.im : p2m_FourCubes_MinimumTestFunctionField_E)*QuadraticAlgebra.omega = integral v := by
        apply QuadraticAlgebra.ext <;> simp [integral, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
      conv_rhs => rw [← hv]
      simp [eisensteinValue, ω]
    exact fun a b h => hint (hf ((he a).symm.trans (h.trans (he b))))
  let g (i : Fin n) : minimumIntersection ω inc :=
    ⟨inverse i, by
      have h := hfield i
      rw [minimum_test_canonical_function_field f hf inc hinc] at h
      exact h⟩
  apply minimum_table_requires_eleven_coordinates ω inc hω hbase hinc g
  intro l
  obtain ⟨r, rfl⟩ := minimumTestCotangentIndex_bijective.2 l
  obtain ⟨P, hP⟩ := hfactor r
  refine ⟨P, Subtype.ext ?_⟩
  rw [← minimum_test_canonical_eq_cotangent_table f inc hinc r, hP]
  change MvPolynomial.aeval inverse P =
    (Subalgebra.val (minimumIntersection ω inc)).comp (MvPolynomial.aeval g) P
  rw [MvPolynomial.comp_aeval]
  rfl



end FourCubes.Minimum

end
