-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor.FloorCellPayload.xyz_real_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:36:29.859668+00:00
-- url     : https://prove2.me/submissions/18ab18c5-19e8-445f-a994-f134fb658160

import Definitions.hex_8f.hex_62.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFloorContract
import Definitions.hex_05.hex_90.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFloorPayloads
import Definitions.hex_45.hex_64.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowContract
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
import Theorems.hex_a4.hex_cc.Thm_HlawkaDiagonal_v1_HlawkaSchatten_AboveExponent_Checks_MainFloor_FloorParameters_check_sound
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor

/-- All original admissibility clauses are already finite checked, at every vertex. -/
private theorem FloorCellPayload.admissible (cell : FloorCellPayload) (v : Fin cell.vertexCount) :
    (cell.parameters v).Admissible :=
  (FloorParameters.check_sound (cell.bindings v 0)).1
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor

/-- A unit-sum hull has a genuine vertex; no fallback vertex is used. -/
private theorem FloorCellPayload.exists_positive_weight (cell : FloorCellPayload)
    (w : Fin cell.vertexCount → ℝ) (hw0 : ∀ v,0 ≤ w v) (hw : (∑ v,w v)=1) :
    ∃ v,0<w v := by
  have hs : 0<(∑ v,w v) := by rw [hw];norm_num
  obtain ⟨v,hv,hpos⟩ := (Finset.sum_pos_iff_of_nonneg (fun v _ => hw0 v)).mp hs
  exact ⟨v,hpos⟩
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor

/-- The original fixed cell coefficients are nonnegative, paid by the complete finite payload. -/
theorem _root_.solution (cell : FloorCellPayload)
    (w : Fin cell.vertexCount → ℝ) (hw0 : ∀ v,0 ≤ w v) (hw : (∑ v,w v)=1)
    (i : Fin 3) : 0 ≤ (cell.xyz i:ℝ) := by
  obtain ⟨v,hv⟩ := cell.exists_positive_weight w hw0 hw
  have h := (cell.admissible v).1 i
  rw [cell.sameXYZ v] at h
  exact_mod_cast h
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFloor
