-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.ddd_peak_functional_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:55:44.65415+00:00
-- url     : https://prove2.me/submissions/57d86cd7-131f-4a0a-94d6-b7e1e9202eac

import Definitions.hex_11.hex_8e.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_PeakAngularPayment
import Definitions.hex_b2.hex_0d.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_WeightedDddFields
import Definitions.hex_24.hex_cb.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFloorDecomposition
import Definitions.hex_b2.hex_c4.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainPeakBonusPayment
import Definitions.hex_73.hex_09.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainPeakMixture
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

/-- The exact full score retains ALL four bonuses and all3distinct angular multipliers. -/
theorem _root_.solution (n xyz d : Fin 3 → ℝ) (E : Fin 4 → ℝ)
    (t L beta fee : ℝ) (y : Fin 3 → Fin 4 → ℝ) :
    dddPeakFunctional n xyz d E t L beta fee y=
      fee+dddFloorLinear n xyz L t y+(∑ h : Fin 4,E h*peakBonusValue (fun i => y i h) t beta)+
        dddPeakAngular d t L y := by
  have hfin3_01 : (0 : Fin 3) ≠ 1 := by decide
  have hfin3_02 : (0 : Fin 3) ≠ 2 := by decide
  have hfin3_10 : (1 : Fin 3) ≠ 0 := by decide
  have hfin3_12 : (1 : Fin 3) ≠ 2 := by decide
  have hfin3_20 : (2 : Fin 3) ≠ 0 := by decide
  have hfin3_21 : (2 : Fin 3) ≠ 1 := by decide
  have hfin4_01 : (0 : Fin 4) ≠ 1 := by decide
  have hfin4_02 : (0 : Fin 4) ≠ 2 := by decide
  have hfin4_03 : (0 : Fin 4) ≠ 3 := by decide
  have hfin4_10 : (1 : Fin 4) ≠ 0 := by decide
  have hfin4_12 : (1 : Fin 4) ≠ 2 := by decide
  have hfin4_13 : (1 : Fin 4) ≠ 3 := by decide
  have hfin4_20 : (2 : Fin 4) ≠ 0 := by decide
  have hfin4_21 : (2 : Fin 4) ≠ 1 := by decide
  have hfin4_23 : (2 : Fin 4) ≠ 3 := by decide
  have hfin4_30 : (3 : Fin 4) ≠ 0 := by decide
  have hfin4_31 : (3 : Fin 4) ≠ 1 := by decide
  have hfin4_32 : (3 : Fin 4) ≠ 2 := by decide
  have hmk3_2 : (⟨2, by decide⟩ : Fin 3) = (2 : Fin 3) := rfl
  have hmk4_2 : (⟨2, by decide⟩ : Fin 4) = (2 : Fin 4) := rfl
  have hmk4_3 : (⟨3, by decide⟩ : Fin 4) = (3 : Fin 4) := rfl
  norm_num [hfin3_01, hfin3_02, hfin3_10, hfin3_12, hfin3_20, hfin3_21, hfin4_01, hfin4_02, hfin4_03, hfin4_10, hfin4_12, hfin4_13, hfin4_20, hfin4_21, hfin4_23, hfin4_30, hfin4_31, hfin4_32, hmk3_2, hmk4_2, hmk4_3, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, dddPeakFunctional,dddPeakScalar,peakBonusValue,dddFloorLinear,dddPeakAngular,
    Fin.sum_univ_three,Fin.sum_univ_four] <;> ring_nf <;> norm_num [hfin3_01, hfin3_02, hfin3_10, hfin3_12, hfin3_20, hfin3_21, hfin4_01, hfin4_02, hfin4_03, hfin4_10, hfin4_12, hfin4_13, hfin4_20, hfin4_21, hfin4_23, hfin4_30, hfin4_31, hfin4_32, hmk3_2, hmk4_2, hmk4_3] <;> ring <;> simp
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
