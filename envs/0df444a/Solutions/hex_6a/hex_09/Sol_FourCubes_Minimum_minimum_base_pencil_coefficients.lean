-- Prove2me | solution 1 for FourCubes.Minimum.minimum_base_pencil_coefficients
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:33:45.782997+00:00
-- url     : https://prove2.me/submissions/0f151afa-3622-4712-ab53-2d8ea9ba6812

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Int
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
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
import Definitions.hex_03.hex_4f.Def_FourCubesMinimum_FourCubes_MinimumArithmetic
import Definitions.hex_6d.hex_d5.Def_FourCubesMinimum_FourCubes_MinimumGcdTable

set_option autoImplicit false


section

namespace FourCubes.Minimum

























set_option maxHeartbeats 1000000 in
private theorem minimum_rows_vanish_at_base_points :
    ∀ (r : Fin 11) (b : Fin 6), rowValue r (integralMinimumBasePoint b) = (0,0) := by
  decide












/-- Exact binary-cubic expansion using evaluations at the two axes and
at the sum and difference of the two directions. -/
private theorem cubicCoord_binary {R : Type*} [CommRing R] (x y : Triple R) (s t : R)
    (i : Fin 4) :
    2*cubicCoord (addTriple (scaleTriple s x) (scaleTriple t y)) i =
      2*s^3*cubicCoord x i +
      s^2*t*(cubicCoord (addTriple x y) i-cubicCoord (subTriple x y) i-2*cubicCoord y i) +
      s*t^2*(cubicCoord (addTriple x y) i+cubicCoord (subTriple x y) i-2*cubicCoord x i) +
      2*t^3*cubicCoord y i := by
  fin_cases i <;> simp [cubicCoord, addTriple, subTriple, scaleTriple, cubic] <;> ring







section ModularPencil

open Polynomial

attribute [local instance] FourCubes.Minimum.instFactPrimeOfNatNat_fourCubes





























































end ModularPencil

section FractionPencil

open Polynomial





















variable {K : Type*} [Field K] [Algebra p2m_FourCubes_MinimumGcdTable_E K] [IsFractionRing p2m_FourCubes_MinimumGcdTable_E K]













end FractionPencil

section CubicRows

open Polynomial

























end CubicRows

section BasePointPencils

open Polynomial



private theorem basePencil_combination (b v : Triple p2m_FourCubes_MinimumGcdTable_E) (i j : Fin 4) (u : p2m_FourCubes_MinimumGcdTable_E) :
    let Q (t : Triple p2m_FourCubes_MinimumGcdTable_E) := cubicCoord t i + u*cubicCoord t j
    let T := addTriple (mapTriple C b) (scaleTriple X (mapTriple C v))
    2*(cubicCoord T i + C u*cubicCoord T j) =
      C (2*Q b) + C (Q (addTriple b v)-Q (subTriple b v)-2*Q v)*X +
      C (Q (addTriple b v)+Q (subTriple b v)-2*Q b)*X^2 + C (2*Q v)*X^3 := by
  have hc (w : Triple p2m_FourCubes_MinimumGcdTable_E) (l : Fin 4) :
      cubicCoord (mapTriple C w) l = C (cubicCoord w l) := by
    fin_cases l <;>
      simp [cubicCoord, mapTriple, cubic, map_add, map_mul, map_pow, map_sub, map_neg, map_ofNat]
  have hAdd : addTriple (mapTriple C b) (mapTriple C v) = mapTriple C (addTriple b v) := by
    simp [mapTriple, addTriple]
  have hSub : subTriple (mapTriple C b) (mapTriple C v) = mapTriple C (subTriple b v) := by
    simp [mapTriple, subTriple]
  have hOne : scaleTriple (1 : Polynomial p2m_FourCubes_MinimumGcdTable_E) (mapTriple C b) = mapTriple C b := by
    simp [scaleTriple, mapTriple]
  have hx (k : Fin 4) := cubicCoord_binary (mapTriple C b) (mapTriple C v) 1 X k
  simp only [hOne, hAdd, hSub, hc, one_pow, one_mul, pow_two] at hx
  dsimp only
  simp only [map_add, map_sub, map_mul, map_ofNat, pow_two]
  linear_combination hx i + C u * hx j

/-- The linear and quadratic samples are the corresponding coefficients
of the actual polynomial restrictions, multiplied by two. -/
theorem _root_.solution (r : Fin 11) (i : Fin 6) (v : Triple p2m_FourCubes_MinimumGcdTable_E) :
    let b := integralMinimumBasePoint i
    let p := minimumBasePencil r b v
    (2*p.1.coeff 1, 2*p.2.coeff 1) = minimumRowLinearSample r b v ∧
    (2*p.1.coeff 2, 2*p.2.coeff 2) = minimumRowQuadraticSample r b v := by
  dsimp only
  let row := minimumGcdRow r
  let b := integralMinimumBasePoint i
  have atBase : rowValue r b = (0,0) := minimum_rows_vanish_at_base_points r i
  have hl := basePencil_combination b v row.leftFirst row.leftSecond
    (pairRoot QuadraticAlgebra.omega row.leftRoot)
  have hr := basePencil_combination b v row.rightFirst row.rightSecond
    (pairRoot QuadraticAlgebra.omega row.rightRoot)
  have hLeft : cubicCoord b row.leftFirst +
      pairRoot QuadraticAlgebra.omega row.leftRoot*cubicCoord b row.leftSecond = 0 :=
    congrArg Prod.fst atBase
  have hRight : cubicCoord b row.rightFirst +
      pairRoot QuadraticAlgebra.omega row.rightRoot*cubicCoord b row.rightSecond = 0 :=
    congrArg Prod.snd atBase
  constructor <;> apply Prod.ext
  · simpa only [minimumBasePencil, minimumRowPair, minimumSelectPair, cubicCoord, minimumRowLinearSample,
      rowValue, b, row, pairRoot, map_pow, ← map_ofNat C, ← C_mul, coeff_C_mul, coeff_add,
      coeff_C, coeff_X, coeff_X_pow, Nat.one_ne_zero, show (1 : ℕ) ≠ 2 by decide,
      show (1 : ℕ) ≠ 3 by decide, ↓reduceIte, mul_one, mul_zero, zero_add, add_zero] using
      congrArg (fun p : Polynomial p2m_FourCubes_MinimumGcdTable_E => p.coeff 1) hl
  · simpa only [minimumBasePencil, minimumRowPair, minimumSelectPair, cubicCoord, minimumRowLinearSample,
      rowValue, b, row, pairRoot, map_pow, ← map_ofNat C, ← C_mul, coeff_C_mul, coeff_add,
      coeff_C, coeff_X, coeff_X_pow, Nat.one_ne_zero, show (1 : ℕ) ≠ 2 by decide,
      show (1 : ℕ) ≠ 3 by decide, ↓reduceIte, mul_one, mul_zero, zero_add, add_zero] using
      congrArg (fun p : Polynomial p2m_FourCubes_MinimumGcdTable_E => p.coeff 1) hr
  · simp only [hLeft, mul_zero, sub_zero] at hl
    simpa only [minimumBasePencil, minimumRowPair, minimumSelectPair, cubicCoord, minimumRowQuadraticSample,
      rowValue, b, row, pairRoot, map_pow, ← map_ofNat C, ← C_mul, coeff_C_mul, coeff_add,
      coeff_C, coeff_X, coeff_X_pow, show (2 : ℕ) ≠ 0 by decide,
      show (1 : ℕ) ≠ 2 by decide, show (2 : ℕ) ≠ 3 by decide,
      ↓reduceIte, mul_one, mul_zero, zero_add, add_zero] using
      congrArg (fun p : Polynomial p2m_FourCubes_MinimumGcdTable_E => p.coeff 2) hl
  · simp only [hRight, mul_zero, sub_zero] at hr
    simpa only [minimumBasePencil, minimumRowPair, minimumSelectPair, cubicCoord, minimumRowQuadraticSample,
      rowValue, b, row, pairRoot, map_pow, ← map_ofNat C, ← C_mul, coeff_C_mul, coeff_add,
      coeff_C, coeff_X, coeff_X_pow, show (2 : ℕ) ≠ 0 by decide,
      show (1 : ℕ) ≠ 2 by decide, show (2 : ℕ) ≠ 3 by decide,
      ↓reduceIte, mul_one, mul_zero, zero_add, add_zero] using
      congrArg (fun p : Polynomial p2m_FourCubes_MinimumGcdTable_E => p.coeff 2) hr



end BasePointPencils

section DoublePoint







end DoublePoint

end FourCubes.Minimum

end
