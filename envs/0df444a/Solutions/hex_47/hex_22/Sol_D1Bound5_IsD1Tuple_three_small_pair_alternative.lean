-- Prove2me | solution 1 for D1Bound5.IsD1Tuple.three_small_pair_alternative
-- status  : ACCEPTED   (prove)
-- author  : @tp
-- created : 2026-10-23T23:27:51.107061+00:00
-- url     : https://prove2.me/submissions/4ff44704-c762-4924-a33e-a05258637813

import Lean.Elab.Tactic.Omega
import Lean.Util.CollectAxioms
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.PartialFractions
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Insert
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.Interval
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.Norm
import Mathlib.RingTheory.Binomial
import Mathlib.RingTheory.MvPolynomial.Symmetric.Defs
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.Tactic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Definitions.hex_59.hex_49.Def_D1Bound5_IsD1Tuple
import Theorems.hex_61.hex_fe.Thm_D1Bound5_IsD1Tuple_three_anchor_general_detailed_alternative
import Theorems.hex_d3.hex_c8.Thm_D1Bound5_one_le_norm_integer
import Theorems.hex_8a.hex_56.Thm_D1Bound5_three_small_pair_alternative_scalar

section
open scoped NumberField
open Module

namespace D1Bound5



/-- For three small anchors, every ordered pair of large extensions
lies either in the quadratic zero-form window or above a quintic gap.
The weaker coefficient1/400 avoids unnecessary numerical refinement. -/
theorem _root_.solution
    {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    (hK : finrank ℚ K = 2) (phi : K →+* ℂ)
    (a : Fin 5 → 𝓞 K) (ha : IsD1Tuple a)
    (hmon : Monotone (fun i => ‖phi (a i : K)‖))
    (hS : ‖phi (a 2 : K)‖ < 3) (hP : 1000 ≤ ‖phi (a 3 : K)‖) :
    (5*‖phi (a 3 : K)‖^2 < ‖phi (a 4 : K)‖ ∧
      ‖phi (a 4 : K)‖ < 405*‖phi (a 3 : K)‖^2) ∨
      ‖phi (a 3 : K)‖^5/400 < ‖phi (a 4 : K)‖ := by
  have hA : 1 ≤ ‖phi (a 0 : K)‖ := one_le_norm_integer hK phi (ha.2.1 0)
  have hSP : 4*‖phi (a 2 : K)‖ ≤ ‖phi (a 3 : K)‖ := by linarith only [hS,hP]
  exact three_small_pair_alternative_scalar
    ‖phi (a 0 : K)‖ ‖phi (a 1 : K)‖ ‖phi (a 2 : K)‖ ‖phi (a 3 : K)‖ ‖phi (a 4 : K)‖
    hA (hmon (by decide)) (hmon (by decide)) hS hP (hmon (by decide))
    (ha.three_anchor_general_detailed_alternative hK phi a hmon hP hSP)



end D1Bound5
end
