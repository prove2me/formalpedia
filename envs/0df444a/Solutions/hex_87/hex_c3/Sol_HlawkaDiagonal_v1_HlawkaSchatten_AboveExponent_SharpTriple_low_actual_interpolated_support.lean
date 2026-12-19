-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.SharpTriple.low_actual_interpolated_support
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T03:16:33.03495+00:00
-- url     : https://prove2.me/submissions/399625d0-ba63-440d-9233-433349f05fbd

import Definitions.hex_bb.hex_1b.Def_HlawkaDiagonal_v1_Data_AboveExponent_Foundation_CriticalExponent
import Definitions.hex_bf.hex_2f.Def_HlawkaDiagonal_v1_Data_AboveExponent_Geometry_Stationarity
import Definitions.hex_08.hex_33.Def_HlawkaDiagonal_v1_Data_AboveExponent_Reduction_SharpData
import Definitions.hex_64.hex_6f.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Calculus_LowActualExponent
import Definitions.hex_8b.hex_b8.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowArgumentDomains
import Definitions.hex_45.hex_64.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowContract
import Definitions.hex_6a.hex_3c.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowFunctional
import Definitions.hex_de.hex_dd.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowValue
import Definitions.hex_95.hex_a9.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_Support
import Definitions.hex_da.hex_2b.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_ColumnClassification
import Definitions.hex_83.hex_1d.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Geometry_MainActualArguments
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
import Theorems.hex_40.hex_74.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLow_LowParameters_check_sound
import Theorems.hex_62.hex_9c.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLow_LowParameters_endpoint_real_mem
import Theorems.hex_ef.hex_58.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainLow_LowParameters_functional_two_knot_strict
import Theorems.hex_2c.hex_f4.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_low_actual_knot_support
import Theorems.hex_ad.hex_32.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_main_d_argument_domains
import Theorems.hex_aa.hex_59.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_SharpTriple_main_t_argument_domains
import Theorems.hex_ed.hex_0e.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_actual_low_t_mem
namespace HlawkaDiagonal_v1.HlawkaSchatten
end HlawkaDiagonal_v1.HlawkaSchatten
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Geometry
namespace HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
end HlawkaDiagonal_v1.HlawkaSchatten.DiagonalConstruction
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
open HlawkaSchatten HlawkaSchatten.DiagonalConstruction Geometry Checks.MainLow
/-- The entire original CLOSED reciprocal-exponent interpolation consumes the SAME actual quartet. -/
theorem _root_.solution {p : ℝ}
    (hp : criticalExponent < p) (hp3 : p ≤ 3) (Y : SharpTriple p)
    (hw : ∀ i, 0 < stationarityTotal Y.inputs i)
    (hD0 : Y.IsDColumn 0 0) (hD1 : Y.IsDColumn 1 1) (hT : Y.IsTColumn 2 2)
    (hhead : stationarityTotal Y.inputs 2 < Y.pairUnit 2 2)
    (P : LowParameters) (R : Fin 2 → Checks.Support.Row)
    (hbind : ∀ k, P.check k.val (R k) = true) (hcheck : ∀ k, (R k).check = true)
    (b : Fin 2) :
    P.functional (1 / (p - 1)) b (Y.lowActualArguments P b) <
      (2 - lowTrialLine (1 / (p - 1))) * (∑ j : Fin 3, (P.point j : ℝ)) +
        lowTrialLine (1 / (p - 1)) + (∑ j : Fin 4, (P.e j : ℝ)) + (P.u : ℝ) := by
  have hP : P.Admissible := (LowParameters.check_sound (hbind 0)).1
  have hd0 := Y.main_d_argument_domains hp hp3 0 (hw 0) hD0
  have hd1 := Y.main_d_argument_domains hp hp3 1 (hw 1) hD1
  have ht := Y.main_t_argument_domains hp (hw 2) hT hhead (P.endpoint_real_mem b)
  have hD0nonneg (j : Fin 4) : 0 ≤ Y.lowActualArguments P b 0 j.val := by
    have he : Y.lowActualArguments P b 0 j.val = Y.mainDAngularArguments 0 j := by
      fin_cases j <;> rfl
    rw [he]
    exact (hd0 j).1
  have hD1nonneg (j : Fin 4) : 0 ≤ Y.lowActualArguments P b 1 j.val := by
    have he : Y.lowActualArguments P b 1 j.val = Y.mainDAngularArguments 1 j := by
      fin_cases j <;> rfl
    rw [he]
    exact (hd1 j).1
  have hTnonneg (j : Fin 3) : 0 ≤ Y.lowActualArguments P b 2 j.val := by
    have he : Y.lowActualArguments P b 2 j.val =
        Y.mainTAngularArguments (P.endpoints b : ℝ) j := by
      fin_cases j <;> rfl
    rw [he]
    exact (P.endpoint_real_mem b).1.trans (ht j).1
  have hk (k : Fin 2) := Y.low_actual_knot_support hp hp3 hw hD0 hD1 hT hhead
    (hbind k) (hcheck k) b
  exact P.functional_two_knot_strict hP b (Y.lowActualArguments P b)
    (actual_low_t_mem hp hp3) hD0nonneg hD1nonneg hTnonneg hk
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent
