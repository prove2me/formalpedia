-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.certificate_batch_007
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-18T04:53:07.808617+00:00
-- url     : https://prove2.me/submissions/d2c0bf78-c8be-49d0-85c1-72073ab7b0bd

import Definitions.hex_bd.hex_07.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFinal_MainBatch016
import Definitions.hex_ec.hex_5d.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFinal_MainBatch017
import Definitions.hex_21.hex_e6.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainPeakContract
import Definitions.hex_d2.hex_bd.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainPeakFinal_Cell003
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

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked796 : params4.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow796.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked797 : params4.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow797.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked798 : params4.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow798.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked799 : params4.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow799.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked800 : params4.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow800.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked801 : params5.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow801.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked802 : params5.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow802.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked803 : params5.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow803.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked804 : params5.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow804.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked805 : params5.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow805.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked806 : params6.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow806.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked807 : params6.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow807.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked808 : params6.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow808.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked809 : params6.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow809.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked810 : params6.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow810.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked811 : params7.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow811.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked812 : params7.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow812.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked813 : params7.check 2
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow813.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked814 : params7.check 3
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow814.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003
open HlawkaSchatten.AboveExponent.Checks.MainPeak
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked815 : params7.check 4
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow815.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003

theorem solution :
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params4.check 0
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow796.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params4.check 1
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow797.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params4.check 2
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow798.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params4.check 3
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow799.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params4.check 4
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow800.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params5.check 0
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow801.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params5.check 1
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow802.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params5.check 2
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow803.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params5.check 3
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow804.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params5.check 4
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow805.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params6.check 0
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow806.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params6.check 1
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow807.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params6.check 2
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow808.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params6.check 3
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow809.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params6.check 4
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow810.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params7.check 0
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow811.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params7.check 1
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow812.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params7.check 2
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow813.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params7.check 3
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow814.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.params7.check 4
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow815.row = true) := by
  exact ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked796, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked797, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked798, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked799, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked800, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked801, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked802, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked803, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked804, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked805, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked806, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked807, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked808, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked809, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked810, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked811, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked812, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked813, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked814, HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainPeakFinal.Cell003.checked815⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
