-- Prove2me | solution 1 for FourCubes.Minimum.minimum_test_line_dvd
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:38:52.763475+00:00
-- url     : https://prove2.me/submissions/8fbeae21-66c8-4961-a09f-f565bfc61488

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
import Theorems.hex_c5.hex_54.Thm_FourCubes_Minimum_minimum_line_no_exceptional_factor
import Theorems.hex_58.hex_95.Thm_FourCubes_Minimum_minimum_rowPair_line_dvd

set_option autoImplicit false


section

namespace FourCubes.Minimum














































section ModularPencil

open Polynomial

attribute [local instance] FourCubes.Minimum.instFactPrimeOfNatNat_fourCubes





























































end ModularPencil

section FractionPencil

open Polynomial













set_option maxHeartbeats 1000000 in
private theorem minimum_lines_transverse :
    ∀ (r : Fin 11) (i j : Fin 6), (minimumGcdRow r).linePair = some (i,j) →
      lineDet (integralMinimumBasePoint i) (integralMinimumBasePoint j) pencilDirection ≠ 0 := by
  decide

private theorem minimum_line_endpoints_distinct :
    ∀ (r : Fin 11) (i j : Fin 6), (minimumGcdRow r).linePair = some (i,j) → i ≠ j := by
  decide





variable {K : Type*} [Field K] [Algebra p2m_FourCubes_MinimumGcdTable_E K] [IsFractionRing p2m_FourCubes_MinimumGcdTable_E K]













end FractionPencil

section CubicRows

open Polynomial

























end CubicRows

section BasePointPencils

open Polynomial









end BasePointPencils

section DoublePoint







end DoublePoint

end FourCubes.Minimum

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



private theorem test_scale_map {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (s : R) (Q : Quadruple R) :
    (Q.scale s).map f = (Q.map f).scale (f s) := by
  apply Quadruple.ext <;> simp [Quadruple.scale, Quadruple.map]







section ShiftedCoordinates



































variable {F : Type*} [Field F] (g : p2m_FourCubes_MinimumTestFamily_E →+* F) (e y : Fin 6 → F)













private theorem minimumSelectPair_scale {R : Type*} [CommRing R] (ω s : R) (r : MinimumGcdRow)
    (Q : Quadruple R) :
    minimumSelectPair ω r (Q.scale s) =
      (s*(minimumSelectPair ω r Q).1, s*(minimumSelectPair ω r Q).2) := by
  have h (i : Fin 4) : ![(Q.scale s).x, (Q.scale s).y, (Q.scale s).z, (Q.scale s).w] i =
      s * ![Q.x, Q.y, Q.z, Q.w] i := by fin_cases i <;> rfl
  simp only [minimumSelectPair, h]
  apply Prod.ext <;> dsimp only <;> ring









end ShiftedCoordinates

section ExceptionalPencils











end ExceptionalPencils





section CoefficientField

variable {K : Type*} [Field K] (f : p2m_FourCubes_MinimumTestFamily_E →+* K)















private theorem minimumTestL_map : map f (minimumTestL p2m_FourCubes_MinimumTestFamily_E) = minimumTestL K := by
  simp [minimumTestL, map_prod]

private theorem minimumTestVCoord_map (k : Fin 3) :
    map f (minimumTestVCoord k) = minimumShiftedNumerator (f QuadraticAlgebra.omega) k := by
  simp only [minimumTestVCoord, minimumShiftedNumerator, map_add, map_mul,
    minimumTestL, map_X, map_sum, map_prod, map_C, baseCoordinateIntegral_eq]
  apply congrArg₂ (· + ·) rfl
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem minimumTestHOver_mul_L :
    (minimumTestHOver f).scale (minimumTestL K) = cubic (mapTriple (map f) minimumTestV) := by
  have h := congrArg (Quadruple.map (map f : MvPolynomial TestVariable p2m_FourCubes_MinimumTestFamily_E →+* MvPolynomial TestVariable K))
    minimumTestH_mul_L
  rw [test_scale_map, minimumTestL_map, test_cubic_map] at h
  exact h

private theorem lineDet_over_eq (i j : Fin 6) (v : Triple (MvPolynomial TestVariable K)) :
    lineDet (mapTriple (C.comp f) (integralMinimumBasePoint i))
        (mapTriple (C.comp f) (integralMinimumBasePoint j)) v =
      ∑ k : Fin 3, C (minimumLineCoefficients (f QuadraticAlgebra.omega) i j k) *
        ![v.a,v.b,v.c] k := by
  have h (l : Fin 6) : mapTriple (C.comp f) (integralMinimumBasePoint l) =
      mapTriple (C : K →+* MvPolynomial TestVariable K)
        (minimumBasePointValue (f QuadraticAlgebra.omega) l) :=
    congrArg (mapTriple (C : K →+* MvPolynomial TestVariable K)) (basePointIntegral_eq f l)
  rw [h i, h j]
  simp [lineDet, mapTriple, Fin.sum_univ_succ, minimumLineCoefficients]
  ring

private theorem lineDet_testV_eq (i j : Fin 6) (hij : i ≠ j) :
    lineDet (mapTriple (C.comp f) (integralMinimumBasePoint i))
        (mapTriple (C.comp f) (integralMinimumBasePoint j)) (mapTriple (map f) minimumTestV) =
      X (.inl i) * X (.inl j) * minimumLinePolynomial (f QuadraticAlgebra.omega) i j := by
  let A := MvPolynomial TestVariable K
  let F := FractionRing A
  let c : A →ₐ[K] F := IsScalarTower.toAlgHom K A F
  have hc : Function.Injective c := IsFractionRing.injective A F
  have he (k : Fin 3) : ![(mapTriple (map f) minimumTestV).a,
      (mapTriple (map f) minimumTestV).b, (mapTriple (map f) minimumTestV).c] k =
      minimumShiftedNumerator (f QuadraticAlgebra.omega) k := by
    fin_cases k <;> exact minimumTestVCoord_map f _
  have hC (x : K) : c (C x) = algebraMap K F x := c.commutes x
  have hL : ∏ l : Fin 6, c (X (.inl l)) =
      c (X (.inl i)) * c (X (.inl j)) *
        ∏ l ∈ (Finset.univ.erase i).erase j, c (X (.inl l)) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    rw [← Finset.mul_prod_erase (Finset.univ.erase i) _ (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)]
    ring
  apply hc
  rw [lineDet_over_eq]
  simp only [he, map_sum, map_mul, hC, minimumShiftedNumerator_image _ c hc,
    minimum_line_polynomial_image _ c hc, hL]
  conv_rhs => rw [← mul_assoc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring



/-- Each line coordinate divides both selected test polynomials in the
original fifteen-variable ring over the coefficient field. -/
theorem _root_.solution (hf : Function.Injective f) (r : Fin 11) (i j : Fin 6)
    (hij : (minimumGcdRow r).linePair = some (i,j)) :
    let d := minimumLinePolynomial (f QuadraticAlgebra.omega) i j
    let q := minimumTestRow f r
    d ∣ q.1 ∧ d ∣ q.2 := by
  let A := MvPolynomial TestVariable K
  let v := mapTriple (map f) minimumTestV
  let d := minimumLinePolynomial (f QuadraticAlgebra.omega) i j
  have htwo : (2 : K) ≠ 0 := by
    simpa only [map_ofNat, map_zero] using hf.ne (show (2 : p2m_FourCubes_MinimumTestFamily_E) ≠ 0 by decide)
  have h2 : IsUnit (2 : A) := by
    simpa only [map_ofNat] using htwo.isUnit.map (C : K →+* A)
  have htd : IsUnit ((C.comp f : p2m_FourCubes_MinimumTestFamily_E →+* A)
      (lineDet (integralMinimumBasePoint i) (integralMinimumBasePoint j) pencilDirection)) := by
    exact ((map_ne_zero_iff f hf).mpr (minimum_lines_transverse r i j hij)).isUnit.map
      (C : K →+* A)
  have hd := minimum_rowPair_line_dvd (C.comp f) h2 r i j hij v htd
  have hdet := lineDet_testV_eq f i j (minimum_line_endpoints_distinct r i j hij)
  dsimp only [v] at hd
  rw [hdet] at hd
  have hrow : minimumRowPair ((C.comp f : p2m_FourCubes_MinimumTestFamily_E →+* A) QuadraticAlgebra.omega) (minimumGcdRow r) v =
      (minimumTestL K * (minimumTestRow f r).1, minimumTestL K * (minimumTestRow f r).2) := by
    change minimumSelectPair (C (f QuadraticAlgebra.omega)) (minimumGcdRow r) (cubic v) = _
    rw [← minimumTestHOver_mul_L, minimumSelectPair_scale]
    rfl
  rw [hrow] at hd
  have hrel : IsRelPrime d (minimumTestL K) := by
    apply IsRelPrime.prod_right
    intro k _
    have hp : Prime (X (.inl k) : A) := X_prime
    exact (hp.irreducible.isRelPrime_iff_not_dvd.mpr (minimum_line_no_exceptional_factor f hf i j k
      (minimum_line_endpoints_distinct r i j hij))).symm
  exact ⟨hrel.dvd_of_dvd_mul_left ((dvd_mul_left d _).trans hd.1),
    hrel.dvd_of_dvd_mul_left ((dvd_mul_left d _).trans hd.2)⟩



















































end CoefficientField

section OrdinaryCoordinates































































































end OrdinaryCoordinates

end FourCubes.Minimum

end
