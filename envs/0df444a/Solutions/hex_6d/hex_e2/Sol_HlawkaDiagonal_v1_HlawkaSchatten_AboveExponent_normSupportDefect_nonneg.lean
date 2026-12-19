-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.normSupportDefect_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:37:49.686557+00:00
-- url     : https://prove2.me/submissions/65bbb094-7f43-4ec4-a57a-011761be1dad

import Definitions.hex_0e.hex_e2.Def_HlawkaDiagonal_v1_Data_AboveExponent_Calculus_PowerRemainder
import Definitions.hex_33.hex_51.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_Costs
import Definitions.hex_f1.hex_24.Def_HlawkaSchatten_DiagonalConstruction_Basic
import Definitions.hex_da.hex_a2.Def_HlawkaSchatten_DiagonalConstruction_NormHessian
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
import Theorems.hex_65.hex_e7.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_powerRemainder_nonneg
import Theorems.hex_00.hex_3c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Calculus_sum_powerRemainder_eq_unitDefect
import Theorems.hex_9e.hex_1e.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_normSupportDefect_eq_normalized
import Theorems.hex_99.hex_f6.Thm_HlawkaDiagonal_v1_HlawkaSchatten_DiagonalConstruction_lpNorm_rpow

namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Calculus
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus
private theorem support_normalized_unit {p : ℝ} (hp : 0 < p) (v : Fin 3 → ℝ)
    (hv : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v) : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p (fun m => v m/_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v) = 1 := by
  change (∑ m : Fin 3, |v m/_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v|^p) = 1
  simp only [abs_div, abs_of_pos hv, Real.div_rpow (abs_nonneg _) hv.le]
  rw [← Finset.sum_div]
  have hs : (∑ m : Fin 3, |v m|^p) = _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v^p := by
    simpa only [Real.norm_eq_abs] using (lpNorm_rpow hp v).symm
  rw [hs, div_self (Real.rpow_pos_of_pos hv p).ne']
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent


namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Calculus
theorem _root_.solution {p : ℝ} (hp : 2 < p) (v y : Fin 3 → ℝ)
    (hv : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v) (hy : 0 < _root_.HlawkaSchatten.DiagonalConstruction.lpNorm p y) : 0 ≤ normSupportDefect p v y := by
  let X := fun m => v m/_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p v
  let Y := fun m => y m/_root_.HlawkaSchatten.DiagonalConstruction.lpNorm p y
  have hX : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p X = 1 := support_normalized_unit (by linarith only [hp]) v hv
  have hY : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p Y = 1 := support_normalized_unit (by linarith only [hp]) y hy
  have he := sum_powerRemainder_eq_unitDefect hp X Y hX hY
  have hpositive : 0 ≤ 1-_root_.HlawkaSchatten.DiagonalConstruction.powerPair p Y X := by
    rw [← he]
    exact Finset.sum_nonneg fun m _ =>
      mul_nonneg (powerRemainder_nonneg (by linarith only [hp]) _ _) (sq_nonneg _)
  rw [normSupportDefect_eq_normalized hp v y hv hy]
  exact mul_nonneg hv.le hpositive
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
