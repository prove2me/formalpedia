-- Prove2me | solution 1 for FourCubes.Minimum.minimum_base_pencil_nonzero_coefficient
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:36:21.857419+00:00
-- url     : https://prove2.me/submissions/0941e76d-5239-4ebc-87a1-6bcd76e84c79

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
import Theorems.hex_6a.hex_09.Thm_FourCubes_Minimum_minimum_base_pencil_coefficients

set_option autoImplicit false


section

namespace FourCubes.Minimum





























set_option maxHeartbeats 1500000 in
private theorem minimum_rows_linear_samples :
    ∀ (r : Fin 11) (b : Fin 6),
      (∀ k : Fin 3, minimumRowLinearSample r (integralMinimumBasePoint b) (axes k) = (0,0)) ↔
        (minimumGcdRow r).doublePoint = some b := by
  decide

set_option maxHeartbeats 1500000 in
private theorem minimum_rows_double_point_quadratic_witness :
    ∀ (r : Fin 11) (b : Fin 6), (minimumGcdRow r).doublePoint = some b →
      ∃ k : Fin 3, minimumRowQuadraticSample r (integralMinimumBasePoint b) (axes k) ≠ (0,0) := by
  decide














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







/-- In every row the finite axial witnesses give a nonzero coefficient
in order one, or in order two at the designated double point. -/
theorem _root_.solution (r : Fin 11) (i : Fin 6) :
    ∃ v : Triple p2m_FourCubes_MinimumGcdTable_E,
      let n := if (minimumGcdRow r).doublePoint = some i then 2 else 1
      let p := minimumBasePencil r (integralMinimumBasePoint i) v
      (p.1.coeff n, p.2.coeff n) ≠ (0,0) := by
  classical
  by_cases hi : (minimumGcdRow r).doublePoint = some i
  · obtain ⟨k, hk⟩ := minimum_rows_double_point_quadratic_witness r i hi
    refine ⟨axes k, ?_⟩
    simp only [hi, if_true]
    intro hz
    have h := congrArg (fun z : p2m_FourCubes_MinimumGcdTable_E × p2m_FourCubes_MinimumGcdTable_E => (2*z.1,2*z.2)) hz
    exact hk ((minimum_base_pencil_coefficients r i (axes k)).2.symm.trans (by simpa using h))
  · have hn : ¬ ∀ k : Fin 3,
        minimumRowLinearSample r (integralMinimumBasePoint i) (axes k) = (0,0) :=
      fun h => hi ((minimum_rows_linear_samples r i).mp h)
    obtain ⟨k, hk⟩ := not_forall.mp hn
    refine ⟨axes k, ?_⟩
    simp only [hi, if_false]
    intro hz
    have h := congrArg (fun z : p2m_FourCubes_MinimumGcdTable_E × p2m_FourCubes_MinimumGcdTable_E => (2*z.1,2*z.2)) hz
    exact hk ((minimum_base_pencil_coefficients r i (axes k)).1.symm.trans (by simpa using h))

end BasePointPencils

section DoublePoint







end DoublePoint

end FourCubes.Minimum

end
