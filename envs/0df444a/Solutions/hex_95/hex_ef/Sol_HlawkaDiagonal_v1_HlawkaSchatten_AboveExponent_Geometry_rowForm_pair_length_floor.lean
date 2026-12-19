-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry.rowForm_pair_length_floor
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:21:37.897751+00:00
-- url     : https://prove2.me/submissions/9a114c2b-f767-4521-9b0b-1d6946b814bf

import Definitions.hex_09.hex_25.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_Defs
import Definitions.hex_7f.hex_b3.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Projection
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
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
import Theorems.hex_58.hex_0a.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Geometry_rowForm_pair_weight_bound
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
private theorem pair_floor_of_weight {p ell N P : ℝ} (hp : 2 < p)
    (hell1 : ell < 1) (hN : 0 < N) (hP : 0 < P)
    (hw : (P ^ (p - 1))⁻¹ ≤ (2 - ell) / N ^ (p - 1)) :
    N / (2 - ell) ^ (1 / (p - 1)) ≤ P := by
  have hs : 0 < p - 1 := by linarith
  have hA : 0 < 2 - ell := by linarith
  have hNs : 0 < N ^ (p - 1) := Real.rpow_pos_of_pos hN _
  have hPs : 0 < P ^ (p - 1) := Real.rpow_pos_of_pos hP _
  have hm := mul_le_mul_of_nonneg_right ((le_div_iff₀ hNs).mp hw) hPs.le
  have he : (P ^ (p - 1))⁻¹ * N ^ (p - 1) * P ^ (p - 1) = N ^ (p - 1) := by
    calc
      _ = ((P ^ (p - 1))⁻¹ * P ^ (p - 1)) * N ^ (p - 1) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hPs.ne', one_mul]
  rw [he] at hm
  have hroot := Real.rpow_le_rpow (Real.rpow_nonneg hN.le _) hm (one_div_pos.mpr hs).le
  have hNroot : (N ^ (p - 1)) ^ (1 / (p - 1)) = N := by
    rw [← Real.rpow_mul hN.le, mul_one_div_cancel hs.ne', Real.rpow_one]
  have hProot : (P ^ (p - 1)) ^ (1 / (p - 1)) = P := by
    rw [← Real.rpow_mul hP.le, mul_one_div_cancel hs.ne', Real.rpow_one]
  rw [hNroot, Real.mul_rpow hA.le (Real.rpow_nonneg hP.le _), hProot] at hroot
  apply (div_le_iff₀ (Real.rpow_pos_of_pos hA _)).mpr
  nlinarith only [hroot]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
private theorem projectionPrev_next (i : Fin 3) : projectionPrev (projectionNext i) = i := by
  fin_cases i <;> decide
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
private theorem projectionNext_prev (i : Fin 3) : projectionNext (projectionPrev i) = i := by
  fin_cases i <;> decide
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
/-- The pair opposite an input has the floor from both other actual input lengths. -/
theorem _root_.solution {n : ℕ} {p ell : ℝ} (hp : 2 < p)
    (hell0 : 0 < ell) (hell1 : ell < 1)
    (hcost : ∀ a b c : Fin (n + 1) → ℝ, pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) a b c ≤
      (2 - ell) * inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) a b c + ell * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (a + b + c))
    (X : Fin 3 → Fin n → ℝ)
    (heq : pairSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (X 0) (X 1) (X 2) =
      (2 - ell) * inputSizeSum (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p) (X 0) (X 1) (X 2) +
        ell * _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal X))
    (hx : ∀ i, 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X i))
    (hb : ∀ i, 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X i))
    (hw : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal X))
    (hn : ∀ i, _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X i) ≤ _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityTotal X)) (i : Fin 3) :
    max (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X (projectionNext i))) (_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (X (projectionPrev i))) /
      (2 - ell) ^ (1 / (p - 1)) ≤ _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p (stationarityPair X i) := by
  have hnxt := (rowForm_pair_weight_bound hp hell0 hell1 hcost X heq hx hb hw hn
    (projectionNext i)).2
  have hprv := (rowForm_pair_weight_bound hp hell0 hell1 hcost X heq hx hb hw hn
    (projectionPrev i)).1
  rw [projectionPrev_next] at hnxt
  rw [projectionNext_prev] at hprv
  have hA : 0 < (2 - ell) ^ (1 / (p - 1)) := Real.rpow_pos_of_pos (by linarith) _
  apply (div_le_iff₀ hA).mpr
  apply max_le
  · exact (div_le_iff₀ hA).mp (pair_floor_of_weight hp hell1 (hx _) (hb i) hnxt)
  · exact (div_le_iff₀ hA).mp (pair_floor_of_weight hp hell1 (hx _) (hb i) hprv)
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
