-- Prove2me | solution 1 for FourCubes.Minimum.minimum_ordinary_test_no_fixed_prime
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:58:11.372274+00:00
-- url     : https://prove2.me/submissions/699fad33-ed52-46e2-950b-24f8ba109117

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



theorem _root_.solution (p : ℕ) (hp : p.Prime) :
    ∃ j : Fin 4, ¬ (p : ℤ) ∣ (minimumOrdinaryTestCoordinate j).eval minimumOrdinaryBaseInput := by
  have hx : (minimumOrdinaryTestCoordinate 0).eval minimumOrdinaryBaseInput = 3 :=
    congrArg Quadruple.x minimum_test_ordinary_base_value
  have hz : (minimumOrdinaryTestCoordinate 2).eval minimumOrdinaryBaseInput = 5 :=
    congrArg Quadruple.z minimum_test_ordinary_base_value
  by_cases h : (p : ℤ) ∣ 3
  · refine ⟨2, fun hdiv => ?_⟩
    rw [hz] at hdiv
    have h1 : (p : ℤ) ∣ 1 := (show (2 : ℤ)*3-5 = 1 by decide) ▸
      Int.dvd_sub (dvd_mul_of_dvd_right h 2) hdiv
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp h1)
  · exact ⟨0,hx.symm ▸ h⟩















end FourCubes.Minimum

end
