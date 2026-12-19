-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor.main_floor_actual_input_domain
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:35:07.716197+00:00
-- url     : https://prove2.me/submissions/8815d5e4-f11f-4134-a5f3-5ede98bd2e29

import Definitions.hex_e9.hex_d3.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_CurveTrial
import Definitions.hex_8f.hex_62.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFloorContract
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
import Theorems.hex_5e.hex_b8.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainFloor_main_floor_knot_orders
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
open HlawkaSchatten.AboveExponent Checks.MainLow
private theorem main_floor_adjacent_input_caps (j : Fin 4) :
    0<(mainInputCap (curveNext j):ℝ) ∧
      (mainInputCap (curveNext j):ℝ) ≤ (mainInputCap j.castSucc:ℝ) := by
  fin_cases j <;> norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, mainInputCap,curveNext]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
open HlawkaSchatten.AboveExponent Checks.MainLow
/-- No added angular guard: the actual original charge pays both endpoint domains. -/
theorem _root_.solution (j : Fin 4) {ell y : ℝ}
    (hy : 0 ≤ y) (hy1 : y ≤ 1) (hell : ell ≤ (curveKnotL j.castSucc:ℝ))
    (hcharge : (2-ell)*y ≤ 1) :
    y ≤ (mainInputCap (curveNext j):ℝ) ∧ y ≤ (mainInputCap j.castSucc:ℝ) := by
  have hcap : y ≤ (mainInputCap (curveNext j):ℝ) := by
    by_cases hj : j=0
    · subst j
      simpa [mainInputCap,curveNext] using hy1
    · have hd : 0<2-(curveKnotL j.castSucc:ℝ) := sub_pos.mpr (main_floor_knot_orders j).2.2.2.2
      have he : (mainInputCap (curveNext j):ℝ)=1/(2-(curveKnotL j.castSucc:ℝ)) := by
        fin_cases j <;> norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, mainInputCap,curveKnotL,curveNext] at *
      rw [he]
      apply (le_div_iff₀ hd).mpr
      have h := mul_le_mul_of_nonneg_right (show 2-(curveKnotL j.castSucc:ℝ) ≤ 2-ell by linarith) hy
      nlinarith only [h,hcharge]
  exact ⟨hcap,hcap.trans (main_floor_adjacent_input_caps j).2⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
