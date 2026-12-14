-- Prove2me | solution 1 for FourCubes.Minimum.minimum_ordinary_progression_no_common_factor
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T23:09:55.173933+00:00
-- url     : https://prove2.me/submissions/cf6ec331-6004-4837-aff6-a40b3742c170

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
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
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
import Definitions.hex_76.hex_1e.Def_FourCubesMinimum_FourCubes_MinimumTestFunctionField
import Definitions.hex_67.hex_07.Def_FourCubesMinimum_FourCubes_MinimumGcdNormalization
import Definitions.hex_2e.hex_17.Def_FourCubesMinimum_FourCubes_MinimumPoleResidue
import Definitions.hex_ee.hex_42.Def_FourCubesMinimum_FourCubes_MinimumTestProgression
import Theorems.hex_65.hex_a4.Thm_FourCubes_Minimum_minimum_test_ordinary_no_rational_common_factor

set_option autoImplicit false


section

namespace FourCubes.Minimum

open MvPolynomial











private theorem affinePolynomialSubstitution_map {σ R K : Type*} [CommRing R] [CommRing K]
    (f : R →+* K) (r : σ → R) (M : R) (P : MvPolynomial σ R) :
    map f (affinePolynomialSubstitution r M P) = affinePolynomialSubstitution (f ∘ r) (f M) (map f P) := by
  have h : (map f).comp (affinePolynomialSubstitution r M) =
      (affinePolynomialSubstitution (f ∘ r) (f M)).comp (map f) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [affinePolynomialSubstitution]
    · intro i
      simp [affinePolynomialSubstitution]
  exact DFunLike.congr_fun h P



theorem _root_.solution (r : TestVariable → ℤ) (M : ℤ)
    (hM : M ≠ 0) (p : MvPolynomial TestVariable ℚ)
    (hp : ∀ j, p ∣ map (algebraMap ℤ ℚ)
      (affinePolynomialSubstitution r M (minimumOrdinaryTestCoordinate j))) : IsUnit p := by
  let σ := affinePolynomialEquiv (fun i => (r i : ℚ)) (M : ℚ) (Int.cast_ne_zero.mpr hM)
  have hd (j : Fin 4) : σ.symm p ∣ map (algebraMap ℤ ℚ) (minimumOrdinaryTestCoordinate j) := by
    have hp₀ := hp j
    rw [affinePolynomialSubstitution_map] at hp₀
    change p ∣ σ (map (algebraMap ℤ ℚ) (minimumOrdinaryTestCoordinate j)) at hp₀
    have h₀ : σ.symm p ∣ σ.symm (σ (map (algebraMap ℤ ℚ) (minimumOrdinaryTestCoordinate j))) :=
      map_dvd σ.symm.toRingHom hp₀
    rwa [RingEquiv.symm_apply_apply] at h₀
  have hu := minimum_test_ordinary_no_rational_common_factor (σ.symm p) (hd 0) (hd 1) (hd 2) (hd 3)
  have h : IsUnit (σ (σ.symm p)) := hu.map σ.toRingHom
  rwa [RingEquiv.apply_symm_apply] at h



end FourCubes.Minimum

end
