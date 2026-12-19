-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.certificate_batch_018
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-17T23:54:11.801112+00:00
-- url     : https://prove2.me/submissions/40256fe0-c08a-41a7-9eb8-de023edfcf5a

import Definitions.hex_f4.hex_d1.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFinal_MainBatch007
import Definitions.hex_3d.hex_35.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainFinal_MainBatch008
import Definitions.hex_45.hex_64.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowContract
import Definitions.hex_60.hex_ef.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowFinal_Cell019
import Definitions.hex_5a.hex_c0.Def_HlawkaDiagonal_v1_Data_FinalSupport_AboveExponent_Checks_MainLowFinal_Cell020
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

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked341 : params8.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow341.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked342 : params8.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow342.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked343 : params9.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow343.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked344 : params9.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow344.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked345 : params0.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow345.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked346 : params0.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow346.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked347 : params1.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow347.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked348 : params1.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow348.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked349 : params2.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow349.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked350 : params2.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow350.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked351 : params3.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow351.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked352 : params3.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow352.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked353 : params4.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow353.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked354 : params4.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow354.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked355 : params5.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow355.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked356 : params5.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow356.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked357 : params6.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow357.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked358 : params6.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow358.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked359 : params7.check 0
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow359.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020

namespace HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020
open HlawkaSchatten.AboveExponent.Checks.MainLow
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem checked360 : params7.check 1
    HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow360.row = true := by
  decide +kernel
end HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020

theorem solution :
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.params8.check 0
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow341.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.params8.check 1
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow342.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.params9.check 0
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow343.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.params9.check 1
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow344.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.params0.check 0
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow345.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.params0.check 1
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow346.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.params1.check 0
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow347.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.params1.check 1
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow348.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.params2.check 0
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow349.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.params2.check 1
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow350.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.params3.check 0
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow351.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.params3.check 1
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow352.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.params4.check 0
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow353.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.params4.check 1
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow354.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.params5.check 0
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow355.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.params5.check 1
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow356.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.params6.check 0
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow357.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.params6.check 1
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow358.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.params7.check 0
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow359.row = true) ∧
(_root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.params7.check 1
    _root_.HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainFinal.MainRow360.row = true) := by
  exact ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.checked341, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.checked342, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.checked343, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell019.checked344, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.checked345, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.checked346, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.checked347, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.checked348, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.checked349, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.checked350, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.checked351, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.checked352, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.checked353, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.checked354, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.checked355, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.checked356, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.checked357, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.checked358, ⟨HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.checked359, HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.MainLowFinal.Cell020.checked360⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
