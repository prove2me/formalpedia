-- Prove2me | solution 1 for FourCubes.Minimum.minimum_test_ordinary_no_rational_common_factor
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T23:08:57.108393+00:00
-- url     : https://prove2.me/submissions/3fcbde0c-77bb-453c-83e5-df888c9cd3e3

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
import Theorems.hex_4b.hex_31.Thm_FourCubes_Minimum_minimum_test_ordinary_no_common_factor

set_option autoImplicit false


section

namespace FourCubes.Minimum

open MvPolynomial















/-- The ordinary test family has no common nonconstant divisor over ℚ.
This supplies the polynomial hypothesis of the primitive-value theorem. -/
theorem _root_.solution (p : MvPolynomial TestVariable ℚ)
    (hx : p ∣ map (Int.castRingHom ℚ) minimumTestHOrdinary.x)
    (hy : p ∣ map (Int.castRingHom ℚ) minimumTestHOrdinary.y)
    (hz : p ∣ map (Int.castRingHom ℚ) minimumTestHOrdinary.z)
    (hw : p ∣ map (Int.castRingHom ℚ) minimumTestHOrdinary.w) : IsUnit p := by
  let K := FractionRing p2m_FourCubes_MinimumTestFunctionField_E
  let f : p2m_FourCubes_MinimumTestFunctionField_E →+* K := algebraMap p2m_FourCubes_MinimumTestFunctionField_E K
  let g : ℚ →+* K := Rat.castHom K
  have hg : Function.Injective g := Rat.cast_injective
  have hc (q : MvPolynomial TestVariable ℤ) :
      map g (map (Int.castRingHom ℚ) q) = map (Int.castRingHom K) q := by
    have hi : g.comp (Int.castRingHom ℚ) = Int.castRingHom K := by
      apply RingHom.ext
      intro i
      exact map_intCast g i
    rw [MvPolynomial.map_map, hi]
  have hd (q : MvPolynomial TestVariable ℤ) (h : p ∣ map (Int.castRingHom ℚ) q) :
      map g p ∣ map (Int.castRingHom K) q := hc q ▸ map_dvd (map g) h
  have hu := minimum_test_ordinary_no_common_factor f (IsFractionRing.injective p2m_FourCubes_MinimumTestFunctionField_E K) (map g p)
    (hd _ hx) (hd _ hy) (hd _ hz) (hd _ hw)
  obtain ⟨c, hunit, he⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp hu
  have hcoeff : g p.constantCoeff = c := by
    simpa only [constantCoeff_map, constantCoeff_C] using congrArg constantCoeff he
  have hp : p = C p.constantCoeff := (map_injective g hg) (by rw [he, map_C, hcoeff])
  have hnonzero : p.constantCoeff ≠ 0 := by
    intro hz
    exact hunit.ne_zero (by rw [← hcoeff, hz, map_zero])
  exact hp ▸ hnonzero.isUnit.map C

end FourCubes.Minimum

end
