-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.certificate_batch_001
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:52:06.553515+00:00
-- url     : https://prove2.me/submissions/2cbf2b34-53a1-4322-9a0c-431cb30a733d

import Definitions.hex_83.hex_98.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFinal_MainBatch014
import Definitions.hex_21.hex_e6.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainPeakContract
import Definitions.hex_76.hex_18.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainPeakFinal_Cell000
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
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked676 : params0.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow676.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked677 : params0.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow677.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked678 : params0.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow678.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked679 : params0.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow679.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked680 : params0.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow680.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked681 : params1.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow681.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked682 : params1.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow682.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked683 : params1.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow683.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked684 : params1.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow684.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked685 : params1.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow685.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked686 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow686.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked687 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow687.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked688 : params2.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow688.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked689 : params2.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow689.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked690 : params2.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow690.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked691 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow691.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked692 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow692.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked693 : params3.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow693.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked694 : params3.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow694.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked695 : params3.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow695.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000

theorem solution :
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.params0.check 0
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow676.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.params0.check 1
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow677.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.params0.check 2
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow678.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.params0.check 3
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow679.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.params0.check 4
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow680.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.params1.check 0
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow681.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.params1.check 1
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow682.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.params1.check 2
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow683.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.params1.check 3
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow684.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.params1.check 4
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow685.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.params2.check 0
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow686.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.params2.check 1
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow687.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.params2.check 2
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow688.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.params2.check 3
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow689.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.params2.check 4
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow690.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.params3.check 0
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow691.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.params3.check 1
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow692.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.params3.check 2
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow693.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.params3.check 3
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow694.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.params3.check 4
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow695.row = true) := by
  exact ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.checked676, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.checked677, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.checked678, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.checked679, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.checked680, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.checked681, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.checked682, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.checked683, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.checked684, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.checked685, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.checked686, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.checked687, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.checked688, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.checked689, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.checked690, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.checked691, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.checked692, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.checked693, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.checked694, HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell000.checked695⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
