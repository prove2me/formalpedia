-- Prove2me | solution 1 for FourCubes.Minimum.minimum_testH_no_common_factor
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T23:06:30.613828+00:00
-- url     : https://prove2.me/submissions/bbd49f77-f84e-414f-800d-46d71c61e211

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
import Theorems.hex_8b.hex_ea.Thm_FourCubes_Minimum_minimum_test_canonical_common_divisors

set_option autoImplicit false


section

namespace FourCubes.Minimum

set_option maxHeartbeats 2500000

open MvPolynomial







































section ShiftedCoordinates



































variable {F : Type*} [Field F] (g : p2m_FourCubes_MinimumTestFamily_E →+* F) (e y : Fin 6 → F)























end ShiftedCoordinates

section ExceptionalPencils











end ExceptionalPencils





section CoefficientField

variable {K : Type*} [Field K] (f : p2m_FourCubes_MinimumTestFamily_E →+* K)





































































/-- The primitive-value argument uses the two different exceptional
rows to exclude a common polynomial factor of all four coordinates. -/
theorem _root_.solution (hf : Function.Injective f) (p : MvPolynomial TestVariable K)
    (hx : p ∣ (minimumTestHOver f).x) (hy : p ∣ (minimumTestHOver f).y)
    (hz : p ∣ (minimumTestHOver f).z) (hw : p ∣ (minimumTestHOver f).w) : IsUnit p := by
  let H := minimumTestHOver f
  have h (i : Fin 4) : p ∣ ![H.x,H.y,H.z,H.w] i := by
    fin_cases i
    · exact hx
    · exact hy
    · exact hz
    · exact hw
  have hrow (r : Fin 11) : p ∣ minimumTestCanonicalGcd f r :=
    (minimum_test_canonical_common_divisors f hf r p).mp
      ⟨dvd_add (h _) (dvd_mul_of_dvd_right (h _) _),
        dvd_add (h _) (dvd_mul_of_dvd_right (h _) _)⟩
  have h3 : p ∣ (X (.inl (3 : Fin 6)) : MvPolynomial TestVariable K) := hrow 1
  have h2 : p ∣ (X (.inl (2 : Fin 6)) : MvPolynomial TestVariable K) := hrow 2
  have hp : Prime (X (.inl (3 : Fin 6)) : MvPolynomial TestVariable K) := X_prime
  exact (hp.irreducible.isRelPrime_iff_not_dvd.mpr (fun hd => (by decide : (3 : Fin 6) ≠ 2)
    (Sum.inl.inj (X_dvd_X.mp hd)))) h3 h2









end CoefficientField

section OrdinaryCoordinates































































































end OrdinaryCoordinates

end FourCubes.Minimum

end
