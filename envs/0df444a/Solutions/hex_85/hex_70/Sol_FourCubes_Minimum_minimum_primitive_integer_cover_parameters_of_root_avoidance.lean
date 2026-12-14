-- Prove2me | solution 1 for FourCubes.Minimum.minimum_primitive_integer_cover_parameters_of_root_avoidance
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T23:13:42.080675+00:00
-- url     : https://prove2.me/submissions/18da14b9-aeb8-4320-8ddb-e76aaf408c91

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Int.NatAbs
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Order.PiLex
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.RingTheory.AlgebraicIndependent.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.IntegralNormalization
import Mathlib.RingTheory.Polynomial.ScaleRoots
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
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_21.hex_1a.Def_FourCubesMinimum_FourCubes_IntegerBoxSieve
import Definitions.hex_af.hex_ec.Def_FourCubesMinimum_FourCubes_MinimumBranchDegree
import Definitions.hex_15.hex_23.Def_FourCubesMinimum_FourCubes_MinimumQuadraticDescent
import Definitions.hex_01.hex_12.Def_FourCubesMinimum_FourCubes_PolynomialShear
import Definitions.hex_95.hex_8a.Def_FourCubesMinimum_FourCubes_CommonFactor
import Definitions.hex_80.hex_d5.Def_FourCubesMinimum_FourCubes_CoprimeEliminationCertificate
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
import Definitions.hex_de.hex_13.Def_FourCubesMinimum_FourCubes_MinimumRationalFunctionField
import Definitions.hex_2e.hex_17.Def_FourCubesMinimum_FourCubes_MinimumPoleResidue
import Definitions.hex_c3.hex_1b.Def_FourCubesMinimum_FourCubes_MinimumRationalTableField
import Definitions.hex_a5.hex_c3.Def_FourCubesMinimum_FourCubes_MinimumTableVariety
import Definitions.hex_eb.hex_3c.Def_FourCubesMinimum_FourCubes_MinimumBranchComponents
import Definitions.hex_ee.hex_42.Def_FourCubesMinimum_FourCubes_MinimumTestProgression
import Definitions.hex_c0.hex_e7.Def_FourCubesMinimum_FourCubes_MinimumBranchDenominator
import Definitions.hex_da.hex_a6.Def_FourCubesMinimum_FourCubes_MinimumDensity
import Definitions.hex_04.hex_04.Def_FourCubesMinimum_FourCubes_MinimumCoprimeSieve
import Definitions.hex_d6.hex_28.Def_FourCubesMinimum_FourCubes_MinimumHilbertNormalization
import Definitions.hex_b1.hex_40.Def_FourCubesMinimum_FourCubes_MinimumCoprimeCertificate
import Definitions.hex_86.hex_48.Def_FourCubesMinimum_FourCubes_MinimumRootAvoidance
import Definitions.hex_f8.hex_5d.Def_FourCubesMinimum_FourCubes_MinimumPrimitiveCover
import Theorems.hex_07.hex_07.Thm_FourCubes_Minimum_finite_minimum_integer_cover_rational_table_on_open
import Theorems.hex_2c.hex_02.Thm_FourCubes_Minimum_minimum_primitive_input_avoids_table_maps_of_root_avoidance
import Theorems.hex_61.hex_2d.Thm_FourCubes_Minimum_minimum_table_principal_open
import Theorems.hex_34.hex_7a.Thm_FourCubes_Minimum_minimum_test_ordinary_conjugation

set_option autoImplicit false


section

/-!
# The eleven-parameter four-cube formula

The forward formula is the one in the English v1.2 preprint. The definitions
follow its six linear forms and its four signed products. All evaluation uses
ring operations. The nonzero polynomial used for cancellation is distinct from
its value at a particular input, which is allowed to vanish.
-/

namespace FourCubes



namespace Eisenstein

variable {R : Type*} [CommRing R]





































end Eisenstein

open Eisenstein (conj generator lambda norm omega scalar)







namespace Quadruple

variable {R S : Type*}









private theorem cubeSum_scale [CommRing R] (d : R) (q : Quadruple R) :
    (q.scale d).cubeSum = d ^ 3 * q.cubeSum := by
  simp only [scale, cubeSum]
  ring



private theorem cubeSum_map [CommRing R] [CommRing S] (f : R →+* S) (q : Quadruple R) :
    (q.map f).cubeSum = f q.cubeSum := by
  simp [map, cubeSum]

end Quadruple



section Formula

variable {R : Type*} [CommRing R]


































private theorem cubic_cubeSum (v : Triple R) : (cubic v).cubeSum = 0 := by
  simp only [cubic, Quadruple.cubeSum]
  ring



























end Formula








































end FourCubes

end

section

namespace FourCubes.Minimum

set_option maxHeartbeats 2500000

open MvPolynomial



























private theorem minimumTestH_mul_L : minimumTestH.scale (minimumTestL p2m_FourCubes_MinimumTestFamily_E) = cubic minimumTestV := by
  apply Quadruple.ext
  · exact (minimumTestL_dvd_cubic 0).choose_spec.symm
  · exact (minimumTestL_dvd_cubic 1).choose_spec.symm
  · exact (minimumTestL_dvd_cubic 2).choose_spec.symm
  · exact (minimumTestL_dvd_cubic 3).choose_spec.symm

private theorem minimumTestH_cubeSum : minimumTestH.cubeSum = 0 := by
  have h : (minimumTestL p2m_FourCubes_MinimumTestFamily_E)^3 * minimumTestH.cubeSum = 0 := by
    rw [← Quadruple.cubeSum_scale, minimumTestH_mul_L, cubic_cubeSum]
  have hL : minimumTestL p2m_FourCubes_MinimumTestFamily_E ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun _ _ => X_ne_zero _)
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hL)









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

private theorem minimum_test_ordinary_cubeSum : minimumTestHOrdinary.cubeSum = 0 := by
  apply (map_injective (Int.castRingHom p2m_FourCubes_MinimumTestFamily_E) (Int.cast_injective (α := p2m_FourCubes_MinimumTestFamily_E)))
  rw [← Quadruple.cubeSum_map, minimum_test_ordinary_coefficients, Quadruple.cubeSum_map,
    minimumTestH_cubeSum, map_zero, map_zero]

































end OrdinaryCoordinates

end FourCubes.Minimum

end

section

namespace FourCubes.Minimum

open MvPolynomial














private theorem minimum_ordinary_test_primitive (s : TestVariable → ℤ)
    (h : minimumPrimePrimitive (fun j => (minimumOrdinaryTestCoordinate j).eval s)) :
    let H := minimumTestHOrdinary.map (eval s)
    minimumPrimePrimitive ![H.x,H.y,H.z,H.w] := by
  let H := minimumTestHOrdinary.map (eval s)
  have he : (![H.x,H.y,H.z,H.w] : Fin 4 → ℤ) =
      fun j => (minimumOrdinaryTestCoordinate j).eval s := by
    funext j
    fin_cases j <;> rfl
  change minimumPrimePrimitive ![H.x,H.y,H.z,H.w]
  rwa [he]

/-- A finite polynomial cover of the primitive integer solutions has a
map with at least ten parameters, given the two upstream density theorems. -/
theorem _root_.solution
    (hRoots : MinimumPrimitiveRootAvoidance)
    {ι : Type*} [Finite ι] (n : ι → ℕ)
    (f : (b : ι) → Quadruple (MvPolynomial (Fin (n b)) ℤ))
    (hf : ∀ b, (f b).cubeSum = 0)
    (hcover : ∀ q : Quadruple ℤ, q.cubeSum = 0 →
      minimumPrimePrimitive ![q.x,q.y,q.z,q.w] →
      ∃ (b : ι) (t : Fin (n b) → ℤ), (f b).map (eval t) = q ∨
        (f b).map (eval t) = q.scale (-1)) :
    ∃ b : ι, 10 ≤ n b := by
  classical
  by_contra! hn
  choose family hfamily using fun b => finite_minimum_integer_cover_rational_table_on_open (f b) (hf b)
  letI := Fintype.ofFinite ι
  let I := Σ b : ι, ↥(family b)
  let a (j : I) (i : Fin 11 × Bool) := j.2.val i.1 i.2
  obtain ⟨D,hD,hopen⟩ := minimum_table_principal_open
  obtain ⟨s,_,hs,hd,hno⟩ := minimum_primitive_input_avoids_table_maps_of_root_avoidance hRoots
    (fun j : I => n j.1) a (fun _ => ⊥) (fun j => Or.inl (Nat.le_of_lt_succ (hn j.1)))
    1 (by decide) D hD
  let q := minimumTestHOrdinary.map (eval s)
  have hq : q.cubeSum = 0 := by
    dsimp only [q]
    rw [Quadruple.cubeSum_map,minimum_test_ordinary_cubeSum,map_zero]
  have hprim : minimumPrimePrimitive ![q.x,q.y,q.z,q.w] := minimum_ordinary_test_primitive s hs
  obtain ⟨b,t,ht⟩ := hcover q hq hprim
  obtain ⟨G,hG,hvalue⟩ := hfamily b t s hprim (hopen s hd) ht
  exact hno ⟨b,⟨G,hG⟩⟩ t bot_le (fun i => hvalue i.1 i.2)



end FourCubes.Minimum

end
