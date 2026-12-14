-- Prove2me | solution 1 for FourCubes.Minimum.minimum_fraction_pencil_line
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:36:27.123568+00:00
-- url     : https://prove2.me/submissions/8937b22a-846f-4deb-bc84-20bf6a0b3288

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







variable {K : Type*} [Field K] [Algebra p2m_FourCubes_MinimumGcdTable_E K] [IsFractionRing p2m_FourCubes_MinimumGcdTable_E K]



/-- Each of the five line rows has the indicated degree-one common divisor
over the fraction field of the Eisenstein integers. -/
theorem _root_.solution (r : Fin 11) (i j : Fin 6)
    (hij : (minimumGcdRow r).linePair = some (i,j)) :
    minimumPencilLine K i j ∣ (minimumPencilPair (algebraMap p2m_FourCubes_MinimumGcdTable_E K QuadraticAlgebra.omega) r).1 ∧
    minimumPencilLine K i j ∣ (minimumPencilPair (algebraMap p2m_FourCubes_MinimumGcdTable_E K QuadraticAlgebra.omega) r).2 ∧
    (minimumPencilLine K i j).natDegree = 1 := by
  let f := algebraMap p2m_FourCubes_MinimumGcdTable_E K
  let v : Triple (Polynomial K) := ⟨C 2+C 7*X,C (-3)+C 11*X,C 5-C 13*X⟩
  have h2 : (2 : K) ≠ 0 := by
    simpa only [map_ofNat, map_zero] using
      (IsFractionRing.injective p2m_FourCubes_MinimumGcdTable_E K).ne (show (2 : p2m_FourCubes_MinimumGcdTable_E) ≠ 0 by decide)
  have hd : f (lineDet (integralMinimumBasePoint i) (integralMinimumBasePoint j) pencilDirection) ≠ 0 := by
    simpa only [map_zero] using
      (IsFractionRing.injective p2m_FourCubes_MinimumGcdTable_E K).ne (minimum_lines_transverse r i j hij)
  have hC2 : IsUnit (2 : Polynomial K) :=
    map_ofNat (C : K →+* Polynomial K) 2 ▸ (isUnit_iff_ne_zero.mpr h2).map C
  have hpair := minimum_rowPair_line_dvd (C.comp f) hC2
    r i j hij v ((isUnit_iff_ne_zero.mpr hd).map C)
  have he : lineDet (mapTriple (C.comp f) (integralMinimumBasePoint i))
      (mapTriple (C.comp f) (integralMinimumBasePoint j)) v = minimumPencilLine K i j := by
    simp only [lineDet, mapTriple, v, minimumPencilLine, pencilOrigin, pencilDirection,
      RingHom.comp_apply, map_add, map_sub, map_mul, map_neg, map_ofNat, f]
    ring
  rw [he] at hpair
  exact ⟨hpair.1, hpair.2, by
    unfold minimumPencilLine
    rw [add_comm, natDegree_add_C, natDegree_C_mul_X _ hd]⟩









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
