-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.unit_pair_chart_data
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T22:24:08.872979+00:00
-- url     : https://prove2.me/submissions/7aab0839-244f-4bfd-9a7a-f737245b262a

import Definitions.hex_1c.hex_f7.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_LargePairBase
import Definitions.hex_7d.hex_3c.Def_HlawkaDiagonal_v1_Data_AboveExponent_Comparison_PairChart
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
import Theorems.hex_23.hex_f0.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_pairOffNorm_rpow

namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff


namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction
theorem _root_.solution {p : ℝ} (hp : 0 < p) (v : Fin 3 → ℝ)
    (hv : _root_.HlawkaSchatten.DiagonalConstruction.powerSum p v = 1) (hb : 0 < v 0) :
    pairOffNorm p v < 1 ∧ v 0 = largePairB p (pairOffNorm p v) ∧
      |v 1| ≤ pairOffNorm p v ∧ |v 2| ≤ pairOffNorm p v := by
  have hT := pairOffNorm_rpow hp v
  have hsum : (v 0)^p+|v 1|^p+|v 2|^p = 1 := by
    simpa only [_root_.HlawkaSchatten.DiagonalConstruction.powerSum, Fin.sum_univ_three, abs_of_pos hb] using hv
  have hpow : (v 0)^p = 1-(pairOffNorm p v)^p := by linarith only [hT.2, hsum]
  have hT1 : pairOffNorm p v < 1 := by
    apply (Real.rpow_lt_rpow_iff hT.1 zero_le_one hp).mp
    rw [Real.one_rpow]
    linarith only [hpow, Real.rpow_pos_of_pos hb p]
  have hbformula : v 0 = largePairB p (pairOffNorm p v) := by
    unfold largePairB
    rw [← hpow]
    simpa only [one_div] using (Real.rpow_rpow_inv hb.le hp.ne').symm
  have h1 : |v 1| ≤ pairOffNorm p v := by
    apply (Real.rpow_le_rpow_iff (abs_nonneg _) hT.1 hp).mp
    linarith only [hT.2, Real.rpow_nonneg (abs_nonneg (v 2)) p]
  have h2 : |v 2| ≤ pairOffNorm p v := by
    apply (Real.rpow_le_rpow_iff (abs_nonneg _) hT.1 hp).mp
    linarith only [hT.2, Real.rpow_nonneg (abs_nonneg (v 1)) p]
  exact ⟨hT1, hbformula, h1, h2⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
