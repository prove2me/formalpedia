-- Prove2me | solution 1 for FourCubes.Minimum.mvPolynomial_fraction_common_divisor
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:59:07.729175+00:00
-- url     : https://prove2.me/submissions/c9f225ee-db55-446b-8b67-2c94f38e9764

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
import Mathlib.RingTheory.Localization.Integer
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
import Definitions.hex_c3.hex_ca.Def_FourCubesMinimum_FourCubes_MinimumCoverGcd
import Definitions.hex_67.hex_07.Def_FourCubesMinimum_FourCubes_MinimumGcdNormalization
import Theorems.hex_27.hex_9e.Thm_FourCubes_Minimum_mvPolynomial_clear_denominator

set_option autoImplicit false


section

namespace FourCubes.Minimum

open MvPolynomial



section FractionCoefficients

variable {R K σ : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]



/-- Every common divisor after extension to the fraction field divides
the image of the integral gcd. Clearing denominators of the divisor
and both quotients gives a common divisor of two common multiples. -/
theorem _root_.solution [GCDMonoid (MvPolynomial σ R)]
    (A B : MvPolynomial σ R) (d : MvPolynomial σ K)
    (hA : d ∣ map (algebraMap R K) A) (hB : d ∣ map (algebraMap R K) B) :
    d ∣ map (algebraMap R K) (gcd A B) := by
  let f := algebraMap R K
  obtain ⟨u,hu⟩ := hA
  obtain ⟨v,hv⟩ := hB
  obtain ⟨c,hc,d₀,hd₀⟩ := mvPolynomial_clear_denominator (R := R) d
  obtain ⟨s,hs,u₀,hu₀⟩ := mvPolynomial_clear_denominator (R := R) u
  obtain ⟨t,ht,v₀,hv₀⟩ := mvPolynomial_clear_denominator (R := R) v
  change map f A = d*u at hu
  change map f B = d*v at hv
  change map f d₀ = C (f c)*d at hd₀
  change map f u₀ = C (f s)*u at hu₀
  change map f v₀ = C (f t)*v at hv₀
  let m : MvPolynomial σ R := C (c*s*t)
  have inj := map_injective (σ := σ) f (IsFractionRing.injective R K)
  have hmA : d₀ ∣ m*A := by
    refine ⟨C t*u₀, inj ?_⟩
    simp only [m, map_mul, map_C, hu, hd₀, hu₀]
    ring
  have hmB : d₀ ∣ m*B := by
    refine ⟨C s*v₀, inj ?_⟩
    simp only [m, map_mul, map_C, hv, hd₀, hv₀]
    ring
  have h := map_dvd (map f) ((dvd_gcd hmA hmB).trans (gcd_mul_left' m A B).dvd)
  have hne {a : R} (ha : a ≠ 0) : f a ≠ 0 := (map_ne_zero_iff f (IsFractionRing.injective R K)).mpr ha
  have hc' : IsUnit (C (f c) : MvPolynomial σ K) := (hne hc).isUnit.map C
  have hm' : IsUnit (map f m) := by
    rw [show m = C (c*s*t) from rfl, map_C]
    exact (hne (mul_ne_zero (mul_ne_zero hc hs) ht)).isUnit.map C
  rw [hd₀, map_mul, hc'.mul_left_dvd, hm'.dvd_mul_left] at h
  exact h

end FractionCoefficients















end FourCubes.Minimum

end
