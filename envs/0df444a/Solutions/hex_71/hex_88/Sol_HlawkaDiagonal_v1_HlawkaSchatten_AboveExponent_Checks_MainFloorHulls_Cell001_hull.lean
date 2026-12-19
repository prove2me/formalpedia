-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloorHulls.Cell001.hull
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:49:30.076938+00:00
-- url     : https://prove2.me/submissions/3e5758ac-c2a6-4b93-b087-ce83543e10d6

import Definitions.hex_8f.hex_62.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFloorContract
import Definitions.hex_54.hex_b3.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFloorFinal_Cell001
import Definitions.hex_05.hex_90.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFloorPayloads
import Definitions.hex_2c.hex_8d.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainGeometryFinal_FloorCell1Final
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
import Theorems.hex_e7.hex_64.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainGeometryFinal_FloorCell1_coverage
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloorHulls.Cell001
open HlawkaSchatten.AboveExponent.Checks.MainFloor
private theorem point_identity (v : Fin 8) (j : Fin 3) :
    ((floorCellPayload001.parameters v).point j : ℝ)=HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell1.vertices v j := by
  change (((![HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell001.params0, HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell001.params1, HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell001.params2, HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell001.params3, HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell001.params4, HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell001.params5, HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell001.params6, HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell001.params7] : Fin 8 → FloorParameters) v).point j : ℝ)=HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell1.vertices v j
  fin_cases v <;> fin_cases j <;>
    norm_num [floorCellPayload001,HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell1.vertices,
      HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell001.params0,
      HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell001.params1,
      HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell001.params2,
      HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell001.params3,
      HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell001.params4,
      HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell001.params5,
      HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell001.params6,
      HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell001.params7]
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloorHulls.Cell001

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloorHulls.Cell001
open HlawkaSchatten.AboveExponent.Checks.MainFloor
theorem _root_.solution (a b m : ℝ)
    (h0 : (16 / 25 : ℝ) ≤ (1 : ℝ) * a + (0 : ℝ))
    (h1 : (-21 / 25 : ℝ) ≤ (-1 : ℝ) * a + (0 : ℝ))
    (h2 : (0 : ℝ) ≤ (1 : ℝ) * b + (0 : ℝ))
    (h3 : (-19 / 50 : ℝ) ≤ (-1 : ℝ) * b + (0 : ℝ))
    (h4 : (0 : ℝ) ≤ (1 : ℝ) * m + (0 : ℝ))
    (h5 : (-19 / 50 : ℝ) ≤ (-1 : ℝ) * m + (0 : ℝ))
    (h6 : (0 : ℝ) ≤ (1 : ℝ) * a + (-1 : ℝ) * b + (0 : ℝ))
    (h7 : (0 : ℝ) ≤ (1 : ℝ) * b + (-1 : ℝ) * m + (0 : ℝ))
    (h8 : (1 : ℝ) ≤ (1 : ℝ) * a + (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h9 : (4 / 25 : ℝ) ≤ (1 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    (h10 : (-19 / 50 : ℝ) ≤ (-19 / 50 : ℝ) * a + (-19 / 50 : ℝ) * b + (1 : ℝ) * m + (0 : ℝ))
    : ∃ w : Fin floorCellPayload001.vertexCount → ℝ,(∀ i,0 ≤ w i) ∧ (∑ i,w i)=1 ∧
      ∀ j : Fin 3,(∑ i,w i*((floorCellPayload001.parameters i).point j:ℝ))=(![a,b,m]:Fin 3 → ℝ) j := by
  obtain ⟨w,hw,hsum,ha,hb,hm⟩ := HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell1.coverage a b m h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  refine ⟨w,hw,hsum,?_⟩
  change ∀ j : Fin 3,(∑ i : Fin 8,w i*(((![HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell001.params0, HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell001.params1, HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell001.params2, HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell001.params3, HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell001.params4, HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell001.params5, HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell001.params6, HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell001.params7] : Fin 8 → FloorParameters) i).point j:ℝ))=(![a,b,m]:Fin 3 → ℝ) j
  have hpoint (i : Fin 8) (j : Fin 3) : (((![HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell001.params0, HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell001.params1, HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell001.params2, HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell001.params3, HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell001.params4, HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell001.params5, HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell001.params6, HlawkaSchatten.AboveExponent.Checks.MainFloorFinal.Cell001.params7] : Fin 8 → FloorParameters) i).point j:ℝ)=HlawkaSchatten.AboveExponent.Checks.MainGeometryFinal.FloorCell1.vertices i j := point_identity i j
  intro j
  simp_rw [hpoint]
  fin_cases j
  · simpa using ha
  · simpa using hb
  · simpa using hm
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloorHulls.Cell001
