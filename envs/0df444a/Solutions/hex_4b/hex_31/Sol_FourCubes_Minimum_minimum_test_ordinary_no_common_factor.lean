-- Prove2me | solution 1 for FourCubes.Minimum.minimum_test_ordinary_no_common_factor
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T23:08:07.720097+00:00
-- url     : https://prove2.me/submissions/4384027c-9e4a-457b-b0eb-d207341f92bc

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
import Theorems.hex_5c.hex_b0.Thm_FourCubes_Minimum_minimum_testH_no_common_factor
import Theorems.hex_34.hex_7a.Thm_FourCubes_Minimum_minimum_test_ordinary_conjugation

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















































































end CoefficientField

section OrdinaryCoordinates



























































private theorem minimum_test_ordinary_coefficients :
    minimumTestHOrdinary.map (map (Int.castRingHom p2m_FourCubes_MinimumTestFamily_E)) = minimumTestH.map ordinarySub := by
  let q := minimumTestH.map ordinarySub
  have h : q.map coefficientConj = q := minimum_test_ordinary_conjugation
  apply Quadruple.ext
  · exact map_integralCoefficients q.x (congrArg Quadruple.x h)
  · exact map_integralCoefficients q.y (congrArg Quadruple.y h)
  · exact map_integralCoefficients q.z (congrArg Quadruple.z h)
  · exact map_integralCoefficients q.w (congrArg Quadruple.w h)































private theorem minimum_test_ordinary_over {K : Type*} [Field K] (f : p2m_FourCubes_MinimumTestFamily_E →+* K) :
    minimumTestHOrdinary.map (map (Int.castRingHom K)) =
      (minimumTestHOver f).map (minimumOrdinarySubstitution (f QuadraticAlgebra.omega)) := by
  have hc : f.comp (Int.castRingHom p2m_FourCubes_MinimumTestFamily_E) = Int.castRingHom K := by
    ext z
    exact map_intCast f z
  have he := congrArg (Quadruple.map (map f)) minimum_test_ordinary_coefficients
  have hp (p : MvPolynomial TestVariable p2m_FourCubes_MinimumTestFamily_E) :
      map f (ordinarySub p) = minimumOrdinarySubstitution (f QuadraticAlgebra.omega) (map f p) :=
    DFunLike.congr_fun (minimumOrdinarySubstitution_map f) p
  apply Quadruple.ext
  · simpa only [Quadruple.map, minimumTestHOver, MvPolynomial.map_map, hc, hp] using congrArg Quadruple.x he
  · simpa only [Quadruple.map, minimumTestHOver, MvPolynomial.map_map, hc, hp] using congrArg Quadruple.y he
  · simpa only [Quadruple.map, minimumTestHOver, MvPolynomial.map_map, hc, hp] using congrArg Quadruple.z he
  · simpa only [Quadruple.map, minimumTestHOver, MvPolynomial.map_map, hc, hp] using congrArg Quadruple.w he

/-- The four integral test polynomials in the ordinary coordinates have
no common nonconstant divisor after extending to the Eisenstein field. -/
theorem _root_.solution {K : Type*} [Field K]
    (f : p2m_FourCubes_MinimumTestFamily_E →+* K) (hf : Function.Injective f) (p : MvPolynomial TestVariable K)
    (hx : p ∣ map (Int.castRingHom K) minimumTestHOrdinary.x)
    (hy : p ∣ map (Int.castRingHom K) minimumTestHOrdinary.y)
    (hz : p ∣ map (Int.castRingHom K) minimumTestHOrdinary.z)
    (hw : p ∣ map (Int.castRingHom K) minimumTestHOrdinary.w) :
    IsUnit p := by
  let ω := f QuadraticAlgebra.omega
  have hω : ω ≠ ω^2 := by
    simpa only [ω, map_pow] using hf.ne
      (show (QuadraticAlgebra.omega : p2m_FourCubes_MinimumTestFamily_E) ≠ QuadraticAlgebra.omega^2 by decide)
  let σ := minimumOrdinarySubstitutionEquiv ω hω
  have h (proj : Quadruple (MvPolynomial TestVariable K) → MvPolynomial TestVariable K) :=
    congrArg proj (minimum_test_ordinary_over f)
  have unshift (a b : MvPolynomial TestVariable K) (he : a = σ b) (hd : p ∣ a) :
      σ.symm p ∣ b := by
    have hd' : σ.symm p ∣ σ.symm a := map_dvd σ.symm.toRingHom hd
    rwa [he, RingEquiv.symm_apply_apply] at hd'
  have hu := minimum_testH_no_common_factor f hf (σ.symm p)
    (unshift _ _ (h Quadruple.x) hx) (unshift _ _ (h Quadruple.y) hy)
    (unshift _ _ (h Quadruple.z) hz) (unshift _ _ (h Quadruple.w) hw)
  have hu' : IsUnit (σ (σ.symm p)) := hu.map σ.toRingHom
  rwa [RingEquiv.apply_symm_apply] at hu'

end OrdinaryCoordinates

end FourCubes.Minimum

end
