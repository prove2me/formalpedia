-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_003
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T23:42:33.900222+00:00
-- url     : https://prove2.me/submissions/3b74d645-aa49-42ab-ae56-9e6291e6eec7

import Definitions.hex_a9.hex_70.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFinal_MainBatch001
import Definitions.hex_f6.hex_64.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFinal_MainBatch002
import Definitions.hex_45.hex_64.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowContract
import Definitions.hex_05.hex_68.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowFinal_Cell002
import Definitions.hex_78.hex_14.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowFinal_Cell003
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
namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLow
set_option autoImplicit false
open scoped BigOperators Topology ContDiff

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked41 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow41.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked42 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow42.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked43 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow43.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked44 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow44.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked45 : params4.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow45.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked46 : params4.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow46.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked47 : params5.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow47.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked48 : params5.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow48.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked49 : params6.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow49.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked50 : params6.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow50.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked51 : params7.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow51.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked52 : params7.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow52.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked53 : params0.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow53.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked54 : params0.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow54.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked55 : params1.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow55.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked56 : params1.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow56.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked57 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow57.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked58 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow58.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked59 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow59.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked60 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow60.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003

theorem solution :
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.params2.check 0
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow41.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.params2.check 1
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow42.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.params3.check 0
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow43.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.params3.check 1
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow44.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.params4.check 0
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow45.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.params4.check 1
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow46.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.params5.check 0
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow47.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.params5.check 1
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow48.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.params6.check 0
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow49.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.params6.check 1
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow50.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.params7.check 0
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow51.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.params7.check 1
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow52.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003.params0.check 0
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow53.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003.params0.check 1
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow54.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003.params1.check 0
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow55.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003.params1.check 1
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow56.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003.params2.check 0
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow57.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003.params2.check 1
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow58.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003.params3.check 0
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow59.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003.params3.check 1
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow60.row = true) := by
  exact ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.checked41, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.checked42, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.checked43, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.checked44, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.checked45, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.checked46, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.checked47, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.checked48, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.checked49, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.checked50, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.checked51, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell002.checked52, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003.checked53, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003.checked54, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003.checked55, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003.checked56, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003.checked57, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003.checked58, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003.checked59, HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell003.checked60⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
