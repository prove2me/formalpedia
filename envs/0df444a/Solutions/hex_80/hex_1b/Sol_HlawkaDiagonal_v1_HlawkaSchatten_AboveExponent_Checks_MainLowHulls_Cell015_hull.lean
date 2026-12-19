-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowHulls.Cell015.hull
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:17:45.024359+00:00
-- url     : https://prove2.me/submissions/d97e478e-a3b5-43be-81b3-a5a19971cd2d

import Definitions.hex_b7.hex_71.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_LowCell15Final
import Definitions.hex_45.hex_64.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowContract
import Definitions.hex_67.hex_de.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowFinal_Cell015
import Definitions.hex_8d.hex_f7.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowPayloads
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
import Theorems.hex_c4.hex_31.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_LowCell15_coverage
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowHulls.Cell015
open HlawkaSchatten.AboveExponent.Checks.MainLow
private theorem point_identity (v : Fin 10) (j : Fin 3) :
    ((lowCellPayload015.parameters v).point j : ℝ) = HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell15.vertices v j := by
  change (((![HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params0, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params1, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params2, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params3, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params4, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params5, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params6, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params7, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params8, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params9] : Fin 10 → LowParameters) v).point j : ℝ) = HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell15.vertices v j
  fin_cases v <;> fin_cases j <;>
    norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons, Matrix.tail_cons, lowCellPayload015, HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell15.vertices,
      HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params0,
      HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params1,
      HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params2,
      HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params3,
      HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params4,
      HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params5,
      HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params6,
      HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params7,
      HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params8,
      HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params9]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowHulls.Cell015

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowHulls.Cell015
open HlawkaSchatten.AboveExponent.Checks.MainLow
theorem _root_.solution (a b m : ℝ)
    (h0 : (2 / 5 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-13 / 20 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-8 / 25 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (23 / 50 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-18 / 25 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h8 : (4 / 25 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (1 : ℝ) * a + (-19 / 50 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h11 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (1 : ℝ) * b + (-19 / 50 : ℝ) * m + (0 : ℝ))
    (h12 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    : ∃ w : Fin lowCellPayload015.vertexCount → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1 ∧
        ∀ j : Fin 3, (∑ i, w i * ((lowCellPayload015.parameters i).point j : ℝ)) =
          (![a, b, m] : Fin 3 → ℝ) j := by
  obtain ⟨w, hw, hsum, ha, hb, hm⟩ := HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell15.coverage a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  refine ⟨w, hw, hsum, ?_⟩
  change ∀ j : Fin 3, (∑ i : Fin 10, w i * (((![HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params0, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params1, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params2, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params3, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params4, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params5, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params6, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params7, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params8, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params9] : Fin 10 → LowParameters) i).point j : ℝ)) =
    (![a, b, m] : Fin 3 → ℝ) j
  have hpoint (i : Fin 10) (j : Fin 3) : (((![HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params0, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params1, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params2, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params3, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params4, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params5, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params6, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params7, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params8, HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell015.params9] : Fin 10 → LowParameters) i).point j : ℝ) =
      HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.LowCell15.vertices i j := point_identity i j
  intro j
  simp_rw [hpoint]
  fin_cases j
  · simpa using ha
  · simpa using hb
  · simpa using hm
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowHulls.Cell015
