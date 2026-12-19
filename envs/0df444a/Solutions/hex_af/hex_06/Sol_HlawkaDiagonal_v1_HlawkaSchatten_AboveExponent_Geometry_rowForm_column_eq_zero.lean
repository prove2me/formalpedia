-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry.rowForm_column_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:25:45.02706+00:00
-- url     : https://prove2.me/submissions/66f3d090-2591-4ac6-9ab6-3ce751b58358

import Definitions.hex_09.hex_25.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_Defs
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_a6.hex_da.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_AllRow
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.List.GetD
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sign.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Sign
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
import Theorems.hex_fd.hex_0e.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Geometry_rowForm_nonneg_of_cost_eq
import Theorems.hex_99.hex_f6.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_rpow
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Filter
open scoped Topology
private theorem stationarityTotal_eq_three {n : ℕ} (X : Fin 3 → Fin n → ℝ) :
    stationarityTotal X = X 0 + X 1 + X 2 := Fin.sum_univ_three _
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Filter
open scoped Topology
private theorem inputSizeSum_eq_sum {n : ℕ} (p : ℝ) (X : Fin 3 → Fin n → ℝ) :
    inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (X 0) (X 1) (X 2) = ∑ i, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X i) := by
  simp only [inputSizeSum, Fin.sum_univ_three]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Filter
open scoped Topology
private theorem pairSizeSum_eq_sum {n : ℕ} (p : ℝ) (X : Fin 3 → Fin n → ℝ) :
    pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (X 0) (X 1) (X 2) =
      ∑ i, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X i) := by
  have h0 : stationarityPair X 0 = X 1 + X 2 := by
    rw [stationarityPair, stationarityTotal_eq_three]
    module
  have h1 : stationarityPair X 1 = X 0 + X 2 := by
    rw [stationarityPair, stationarityTotal_eq_three]
    module
  have h2 : stationarityPair X 2 = X 0 + X 1 := by
    rw [stationarityPair, stationarityTotal_eq_three]
    module
  simp only [pairSizeSum, Fin.sum_univ_three, h0, h1, h2]
  ring
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Filter
open scoped Topology
private theorem norm_power_row_sum {n : ℕ} {p : ℝ} (hp : 0 < p)
    (v : Fin n → ℝ) (hv : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v) :
    (∑ m, |v m| ^ p / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v ^ (p - 1)) = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v := by
  rw [← Finset.sum_div]
  have he : (∑ m, |v m| ^ p) = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v ^ p := by
    simpa only [Real.norm_eq_abs] using (lpNorm_rpow hp v).symm
  rw [he, ← Real.rpow_sub hv, show p - (p - 1) = 1 by ring, Real.rpow_one]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Filter
open scoped Topology
private theorem scalarTotal_column {n : ℕ} (X : Fin 3 → Fin n → ℝ) (m : Fin n) :
    scalarTotal (fun i => X i m) = stationarityTotal X m := by
  simp [scalarTotal, stationarityTotal]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Filter
open scoped Topology
private theorem scalarPair_column {n : ℕ} (X : Fin 3 → Fin n → ℝ) (m : Fin n) (i : Fin 3) :
    scalarPair (fun j => X j m) i = stationarityPair X i m := by
  simp [scalarPair, stationarityPair, scalarTotal_column]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Filter
open scoped Topology
private theorem sum_rowForm_eq_cost {n : ℕ} {p : ℝ} (hp : 0 < p) (ell : ℝ)
    (X : Fin 3 → Fin n → ℝ)
    (hx : ∀ i, 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X i)) (hb : ∀ i, 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X i))
    (hw : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal X)) :
    (∑ m, rowForm p ell X (fun i => X i m)) =
      (2 - ell) * inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (X 0) (X 1) (X 2) +
        ell * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal X) - pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (X 0) (X 1) (X 2) := by
  have hi : (∑ m, ∑ i, |X i m| ^ p / _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X i) ^ (p - 1)) =
      ∑ i, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X i) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => norm_power_row_sum hp (X i) (hx i)
  have ht := norm_power_row_sum hp (stationarityTotal X) hw
  have hj : (∑ m, ∑ i, |stationarityPair X i m| ^ p /
      _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X i) ^ (p - 1)) =
      ∑ i, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X i) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => norm_power_row_sum hp (stationarityPair X i) (hb i)
  simp only [rowForm, scalarTotal_column, scalarPair_column, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, hi, ht, hj, inputSizeSum_eq_sum, pairSizeSum_eq_sum]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Filter
open scoped Topology
/-- Every original coordinate is a zero of the globally nonnegative scalar form. -/
theorem _root_.solution {n : ℕ} {p ell : ℝ} (hp : 2 < p)
    (hcost : ∀ a b c : Fin (n + 1) → ℝ, pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) a b c ≤
      (2 - ell) * inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) a b c + ell * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (a + b + c))
    (X : Fin 3 → Fin n → ℝ)
    (heq : pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (X 0) (X 1) (X 2) =
      (2 - ell) * inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (X 0) (X 1) (X 2) +
        ell * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal X))
    (hx : ∀ i, 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X i)) (hb : ∀ i, 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X i))
    (hw : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal X)) (m : Fin n) :
    rowForm p ell X (fun i => X i m) = 0 := by
  have hp0 : 0 < p := by linarith
  have hsum : (∑ k, rowForm p ell X (fun i => X i k)) = 0 := by
    rw [sum_rowForm_eq_cost hp0 ell X hx hb hw]
    linarith [heq]
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ =>
    rowForm_nonneg_of_cost_eq hp hcost X heq hx hb hw (fun i => X i k))).mp hsum m
      (Finset.mem_univ m)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
