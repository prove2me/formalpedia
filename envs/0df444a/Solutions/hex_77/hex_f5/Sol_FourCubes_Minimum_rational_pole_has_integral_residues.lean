-- Prove2me | solution 1 for FourCubes.Minimum.rational_pole_has_integral_residues
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T23:04:55.838285+00:00
-- url     : https://prove2.me/submissions/43b51cc1-11d6-45a9-8a61-4049284a848d

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.PrimitiveElement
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
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Nullstellensatz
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
import Definitions.hex_2e.hex_17.Def_FourCubesMinimum_FourCubes_MinimumPoleResidue
import Theorems.hex_6d.hex_82.Thm_FourCubes_Minimum_exists_algebraic_pole_witness
import Theorems.hex_19.hex_53.Thm_FourCubes_Minimum_fraction_nonpolynomial_has_pole
import Theorems.hex_e8.hex_ba.Thm_FourCubes_Minimum_integral_pole_residue_of_algebraic_extension
import Theorems.hex_27.hex_9e.Thm_FourCubes_Minimum_mvPolynomial_clear_denominator

set_option autoImplicit false


section


namespace FourCubes.Minimum

open Polynomial

















private theorem int_polynomial_pair_of_rational {σ : Type*} (a b : MvPolynomial σ ℚ) :
    ∃ (A B : MvPolynomial σ ℤ) (d : ℤ), d ≠ 0 ∧
      MvPolynomial.map (algebraMap ℤ ℚ) A = MvPolynomial.C (d : ℚ)*a ∧
      MvPolynomial.map (algebraMap ℤ ℚ) B = MvPolynomial.C (d : ℚ)*b := by
  obtain ⟨d,hd,A,hA⟩ := mvPolynomial_clear_denominator (R := ℤ) a
  obtain ⟨e,he,B,hB⟩ := mvPolynomial_clear_denominator (R := ℤ) b
  refine ⟨MvPolynomial.C e*A,MvPolynomial.C d*B,d*e,mul_ne_zero hd he,?_ ,?_⟩
  · rw [map_mul, MvPolynomial.map_C, hA, Int.cast_mul, MvPolynomial.C_mul]
    change MvPolynomial.C (e : ℚ)*(MvPolynomial.C (d : ℚ)*a) = _
    ring
  · rw [map_mul, MvPolynomial.map_C, hB, Int.cast_mul, MvPolynomial.C_mul]
    change MvPolynomial.C (d : ℚ)*(MvPolynomial.C (e : ℚ)*b) = _
    rw [mul_assoc]

/-- A rational inverse coordinate with a genuine pole has an integral
numerator and denominator whose quotient is excluded by congruences at
arbitrarily fresh primes. The same residue preserves a test coordinate. -/
theorem _root_.solution {σ ι : Type*} [Fintype σ]
    (H : ι → MvPolynomial σ ℤ)
    (hH : ∀ p : MvPolynomial σ ℚ, Prime p → ∃ j, ¬ p ∣ MvPolynomial.map (algebraMap ℤ ℚ) (H j))
    (x : FractionRing (MvPolynomial σ ℚ))
    (hx : x ∉ Set.range (algebraMap (MvPolynomial σ ℚ) (FractionRing (MvPolynomial σ ℚ)))) :
    ∃ A B : MvPolynomial σ ℤ, B ≠ 0 ∧
      algebraMap _ _ (MvPolynomial.map (algebraMap ℤ ℚ) A) /
        algebraMap _ _ (MvPolynomial.map (algebraMap ℤ ℚ) B) = x ∧
      ∀ m : ℤ, m ≠ 0 → ∃ (p : ℕ) (r : σ → ℤ) (j : ι),
        p.Prime ∧ ¬ (p : ℤ) ∣ m ∧ (p : ℤ) ∣ B.eval r ∧
          ¬ (p : ℤ) ∣ A.eval r ∧ ¬ (p : ℤ) ∣ (H j).eval r := by
  obtain ⟨a,b,p,hp,hpb,hpa,hb,hfrac⟩ := fraction_nonpolynomial_has_pole x hx
  obtain ⟨s,hsb,hsa,j,hsj⟩ := exists_algebraic_pole_witness (K := AlgebraicClosure ℚ)
    (fun j => MvPolynomial.map (algebraMap ℤ ℚ) (H j)) p a b hp hpb hpa (hH p hp)
  obtain ⟨A,B,d,hd,hA,hB⟩ := int_polynomial_pair_of_rational a b
  have hc : (MvPolynomial.C (d : ℚ) : MvPolynomial σ ℚ) ≠ 0 :=
    MvPolynomial.C_ne_zero.mpr (Int.cast_ne_zero.mpr hd)
  have hb' : B ≠ 0 := by
    intro hz
    exact mul_ne_zero hc hb (by rw [← hB, hz, map_zero])
  let F := FractionRing (MvPolynomial σ ℚ)
  let f := algebraMap (MvPolynomial σ ℚ) F
  have hdc : f (MvPolynomial.C (d : ℚ)) ≠ 0 :=
    (map_ne_zero_iff f (IsFractionRing.injective _ F)).mpr hc
  refine ⟨A,B,hb',?_,fun m hm => ?_⟩
  · change f (MvPolynomial.map (algebraMap ℤ ℚ) A) /
      f (MvPolynomial.map (algebraMap ℤ ℚ) B) = x
    rw [hA, hB, map_mul, map_mul, mul_div_mul_left _ _ hdc]
    exact hfrac
  · have hmap (P : MvPolynomial σ ℤ) :
        MvPolynomial.aeval s (MvPolynomial.map (algebraMap ℤ ℚ) P) = MvPolynomial.aeval s P := by
      simp only [MvPolynomial.aeval_def, MvPolynomial.eval₂_map,
        ← IsScalarTower.algebraMap_eq ℤ ℚ (AlgebraicClosure ℚ)]
    have hdK : (d : AlgebraicClosure ℚ) ≠ 0 :=
      (map_ne_zero_iff (algebraMap ℚ (AlgebraicClosure ℚ)) (algebraMap ℚ _).injective).mpr
        (Int.cast_ne_zero.mpr hd)
    have sb : MvPolynomial.aeval s B = 0 := by
      rw [← hmap, hB]
      simp [hsb]
    have sa : MvPolynomial.aeval s A ≠ 0 := by
      rw [← hmap, hA, map_mul, MvPolynomial.aeval_C, map_intCast]
      exact mul_ne_zero hdK hsa
    obtain ⟨q,r,hq,hqm,hden,hnum,htarget⟩ := integral_pole_residue_of_algebraic_extension
      B A (H j) s m hm sb sa (hmap _ ▸ hsj)
    exact ⟨q,r,j,hq,hqm,hden,hnum,htarget⟩



end FourCubes.Minimum

end
