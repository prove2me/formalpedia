-- Prove2me | solution 1 for FourCubes.Minimum.minimum_table_principal_open
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:59:05.604336+00:00
-- url     : https://prove2.me/submissions/a87b27e6-2951-4277-b7d5-7b0e444b2185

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
import Theorems.hex_de.hex_df.Thm_FourCubes_Minimum_minimumTestH_base_value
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





private theorem minimum_ordinary_eval_substitution (s : TestVariable → ℤ) (p : MvPolynomial TestVariable p2m_FourCubes_MinimumTestFamily_E) :
    eval (fun k => (s k : p2m_FourCubes_MinimumTestFamily_E)) (ordinarySub p) = eval (minimumOrdinaryTestInput s) p := by
  have h : (eval (fun k => (s k : p2m_FourCubes_MinimumTestFamily_E))).comp ordinarySub = eval (minimumOrdinaryTestInput s) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, minimumOrdinarySubstitution, eval₂Hom_C, eval_C]
    · intro i
      simp only [RingHom.comp_apply, eval_X, minimumOrdinaryTestInput]
  exact DFunLike.congr_fun h p

/-- Evaluation of the ordinary integral polynomials agrees with the
Eisenstein test family at the prescribed conjugate inputs. -/
private theorem minimum_test_ordinary_eval (s : TestVariable → ℤ) :
    (minimumTestHOrdinary.map (eval s)).map (Int.castRingHom p2m_FourCubes_MinimumTestFamily_E) =
      minimumTestH.map (eval (minimumOrdinaryTestInput s)) := by
  have he (p : MvPolynomial TestVariable ℤ) :
      (Int.castRingHom p2m_FourCubes_MinimumTestFamily_E) (eval s p) = eval (fun k => (s k : p2m_FourCubes_MinimumTestFamily_E)) (map (Int.castRingHom p2m_FourCubes_MinimumTestFamily_E) p) :=
    (eval₂_comp (Int.castRingHom p2m_FourCubes_MinimumTestFamily_E) s p).trans (eval_map (Int.castRingHom p2m_FourCubes_MinimumTestFamily_E) _ _).symm
  have hf := congrArg (Quadruple.map (eval (fun k => (s k : p2m_FourCubes_MinimumTestFamily_E)))) minimum_test_ordinary_coefficients
  simp only [Quadruple.map, minimum_ordinary_eval_substitution] at hf
  apply Quadruple.ext
  · simpa only [Quadruple.map, he] using congrArg Quadruple.x hf
  · simpa only [Quadruple.map, he] using congrArg Quadruple.y hf
  · simpa only [Quadruple.map, he] using congrArg Quadruple.z hf
  · simpa only [Quadruple.map, he] using congrArg Quadruple.w hf



private theorem minimum_ordinary_base_input :
    minimumOrdinaryTestInput minimumOrdinaryBaseInput = minimumTestBaseInput := by
  funext i
  rcases i with i | (i | k)
  · fin_cases i <;> simp [minimumOrdinaryTestInput, minimumOrdinarySubstitution, ordinaryPair,
      minimumOrdinaryBaseInput, minimumTestBaseInput, ordinaryRealSlot, ordinaryImaginarySlot]
  · fin_cases i <;> simp [minimumOrdinaryTestInput, minimumOrdinarySubstitution, ordinaryPair,
      minimumOrdinaryBaseInput, minimumTestBaseInput, ordinaryRealSlot, ordinaryImaginarySlot]
  · fin_cases k <;> simp [minimumOrdinaryTestInput, minimumOrdinarySubstitution,
      minimumOrdinaryBaseInput, minimumTestBaseInput]

private theorem minimum_test_ordinary_base_value :
    minimumTestHOrdinary.map (eval minimumOrdinaryBaseInput) = ⟨3,-6,5,4⟩ := by
  have h := minimum_test_ordinary_eval minimumOrdinaryBaseInput
  rw [minimum_ordinary_base_input, minimumTestH_base_value] at h
  apply Quadruple.ext
  · exact Int.cast_injective (by simpa only [Quadruple.map, Int.coe_castRingHom, Int.cast_ofNat] using congrArg Quadruple.x h)
  · exact Int.cast_injective (by simpa only [Quadruple.map, Int.coe_castRingHom, Int.cast_neg, Int.cast_ofNat] using congrArg Quadruple.y h)
  · exact Int.cast_injective (by simpa only [Quadruple.map, Int.coe_castRingHom, Int.cast_ofNat] using congrArg Quadruple.z h)
  · exact Int.cast_injective (by simpa only [Quadruple.map, Int.coe_castRingHom, Int.cast_ofNat] using congrArg Quadruple.w h)





















end OrdinaryCoordinates

end FourCubes.Minimum

end

section

namespace FourCubes.Minimum

open MvPolynomial





private theorem minimum_first_row_real_eval (s : TestVariable → ℤ) (i : Fin 11) :
    (minimumFirstRowReal i).eval s =
      ((minimumSelectPair (QuadraticAlgebra.omega : p2m_FourCubes_MinimumPrimitiveCover_E) (minimumGcdRow i)
        (minimumTestH.map (eval (minimumOrdinaryTestInput s)))).1).re := by
  rw [← minimum_test_ordinary_eval]
  let r := minimumGcdRow i
  have h (j : Fin 4) : (![(((minimumTestHOrdinary.map (eval s)).map (Int.castRingHom p2m_FourCubes_MinimumPrimitiveCover_E)).x),
      (((minimumTestHOrdinary.map (eval s)).map (Int.castRingHom p2m_FourCubes_MinimumPrimitiveCover_E)).y),
      (((minimumTestHOrdinary.map (eval s)).map (Int.castRingHom p2m_FourCubes_MinimumPrimitiveCover_E)).z),
      (((minimumTestHOrdinary.map (eval s)).map (Int.castRingHom p2m_FourCubes_MinimumPrimitiveCover_E)).w)] : Fin 4 → p2m_FourCubes_MinimumPrimitiveCover_E) j =
      ((minimumOrdinaryTestCoordinate j).eval s : p2m_FourCubes_MinimumPrimitiveCover_E) := by
    fin_cases j <;> rfl
  dsimp only [minimumFirstRowReal,minimumSelectPair]
  rw [h,h,map_add,map_mul,eval_C]
  simp

/-- A single nonzero polynomial gives an open set on which the first
selected pair sum in each row is nonzero. -/
theorem _root_.solution :
    ∃ D : MinimumOrdinaryPolynomial, D ≠ 0 ∧
      ∀ s : TestVariable → ℤ, D.eval (fun j => (s j : ℚ)) ≠ 0 →
        ∀ i : Fin 11, (minimumSelectPair QuadraticAlgebra.omega (minimumGcdRow i)
            (minimumTestH.map (eval (minimumOrdinaryTestInput s)))).1 ≠ 0 := by
  let D₀ : MvPolynomial TestVariable ℤ := ∏ i : Fin 11, minimumFirstRowReal i
  let α := Int.castRingHom ℚ
  have he (i : Fin 11) : (minimumFirstRowReal i).eval minimumOrdinaryBaseInput ≠ 0 := by
    rw [minimum_first_row_real_eval, ← minimum_test_ordinary_eval, minimum_test_ordinary_base_value]
    revert i
    decide
  have hd₀ : D₀ ≠ 0 := by
    intro h
    have hval : D₀.eval minimumOrdinaryBaseInput ≠ 0 := by
      rw [show D₀ = _ from rfl,map_prod]
      exact Finset.prod_ne_zero_iff.mpr (fun i _ => he i)
    exact hval (by rw [h,map_zero])
  have hα := MvPolynomial.map_injective (σ := TestVariable) α (Int.cast_injective (α := ℚ))
  refine ⟨map α D₀,(map_ne_zero_iff (map α) hα).mpr hd₀,fun s hs i hi => ?_⟩
  have hzero : (minimumFirstRowReal i).eval s = 0 := by
    rw [minimum_first_row_real_eval,hi,QuadraticAlgebra.re_zero]
  have hz : D₀.eval s = 0 := by
    rw [show D₀ = _ from rfl,map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hzero
  apply hs
  rw [eval_map]
  change eval₂ α (α ∘ s) D₀ = 0
  rw [← eval₂_comp, hz, map_zero]












end FourCubes.Minimum

end
