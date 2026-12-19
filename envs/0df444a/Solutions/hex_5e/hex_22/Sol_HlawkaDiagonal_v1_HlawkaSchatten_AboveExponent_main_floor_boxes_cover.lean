-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.main_floor_boxes_cover
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:46:22.864412+00:00
-- url     : https://prove2.me/submissions/f7a3d5ce-16af-48be-b100-1c214a18344e

import Definitions.hex_5e.hex_29.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainFloorBoxes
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
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent

/-- Every original normalized ordered candidate for a failed absolute floor lies in one original closed box. -/
theorem _root_.solution {a b m : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) (hm : m ∈ Set.Icc (0:ℝ) (19/50)) (horder : b ≤ a) :
    ∃ c : Fin 8,(mainFloorBoxes c).Contains a b m := by
  by_cases h0 : a ≤ 16/25
  · refine ⟨0,?_⟩
    change (⟨0,16/25,0,16/25⟩ : MainFloorBox).Contains a b m
    norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, mainFloorBoxes,MainFloorBox.Contains]
    exact ⟨ha.1,h0,hb.1,horder.trans h0,hm.1,hm.2⟩
  by_cases h1 : a ≤ 21/25
  · by_cases hb1 : b ≤ 19/50
    · refine ⟨1,?_⟩
      change (⟨16/25,21/25,0,19/50⟩ : MainFloorBox).Contains a b m
      norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, mainFloorBoxes,MainFloorBox.Contains]
      exact ⟨(lt_of_not_ge h0).le,h1,hb.1,hb1,hm.1,hm.2⟩
    by_cases hb2 : b ≤ 16/25
    · refine ⟨2,?_⟩
      change (⟨16/25,21/25,19/50,16/25⟩ : MainFloorBox).Contains a b m
      norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, mainFloorBoxes,MainFloorBox.Contains]
      exact ⟨(lt_of_not_ge h0).le,h1,(lt_of_not_ge hb1).le,hb2,hm.1,hm.2⟩
    · refine ⟨3,?_⟩
      change (⟨16/25,21/25,16/25,21/25⟩ : MainFloorBox).Contains a b m
      norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, mainFloorBoxes,MainFloorBox.Contains]
      exact ⟨(lt_of_not_ge h0).le,h1,(lt_of_not_ge hb2).le,horder.trans h1,hm.1,hm.2⟩
  · by_cases hb1 : b ≤ 6/25
    · refine ⟨4,?_⟩
      change (⟨21/25,1,0,6/25⟩ : MainFloorBox).Contains a b m
      norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, mainFloorBoxes,MainFloorBox.Contains]
      exact ⟨(lt_of_not_ge h1).le,ha.2,hb.1,hb1,hm.1,hm.2⟩
    by_cases hb2 : b ≤ 12/25
    · refine ⟨5,?_⟩
      change (⟨21/25,1,6/25,12/25⟩ : MainFloorBox).Contains a b m
      norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, mainFloorBoxes,MainFloorBox.Contains]
      exact ⟨(lt_of_not_ge h1).le,ha.2,(lt_of_not_ge hb1).le,hb2,hm.1,hm.2⟩
    by_cases hb3 : b ≤ 18/25
    · refine ⟨6,?_⟩
      change (⟨21/25,1,12/25,18/25⟩ : MainFloorBox).Contains a b m
      norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, mainFloorBoxes,MainFloorBox.Contains]
      exact ⟨(lt_of_not_ge h1).le,ha.2,(lt_of_not_ge hb2).le,hb3,hm.1,hm.2⟩
    · refine ⟨7,?_⟩
      change (⟨21/25,1,18/25,1⟩ : MainFloorBox).Contains a b m
      norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, mainFloorBoxes,MainFloorBox.Contains]
      exact ⟨(lt_of_not_ge h1).le,ha.2,(lt_of_not_ge hb3).le,hb.2,hm.1,hm.2⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
