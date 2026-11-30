-- Prove2me | solution 1 for BianchiIX.hasDerivAt_coreProjectedFlowVariation
-- status  : ACCEPTED   (prove)
-- author  : @trppppp
-- created : 2026-11-04T23:44:55.081703+00:00
-- url     : https://prove2.me/submissions/ca50e988-0782-435a-83eb-07ea640f9e0b

import Definitions.hex_69.hex_0f.Def_BianchiIX_Dynamics_ProjectiveOriginalTime
import Definitions.hex_a3.hex_33.Def_BianchiIX_Dynamics_CoreLinearization
import Definitions.hex_a9.hex_89.Def_BianchiIX_Dynamics_CoreFlowVariation
import Theorems.hex_84.hex_7b.Thm_BianchiIX_fromProjectiveState_constraint
import Theorems.hex_dc.hex_67.Thm_BianchiIX_hasDerivAt_coreClockProjection
import Theorems.hex_b3.hex_f2.Thm_BianchiIX_hasDerivAt_projectiveFlowDifferential_apply
import Theorems.hex_90.hex_a4.Thm_BianchiIX_hasDerivAt_projectiveOriginalFlow
import Theorems.hex_b2.hex_26.Thm_BianchiIX_normalized_constraint_constant
import Theorems.hex_39.hex_0c.Thm_BianchiIX_toProjectiveState_denom_pos
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Module
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.FDeriv.Partial

noncomputable section
open BianchiIX
open Set Filter
open scoped Topology

section
noncomputable section
open BianchiIX
open Set Filter
open scoped Topology

private theorem BianchiIX.normalizedMaxCurve_constraint {x : NormalizedState} {t₀ t : ℝ}
    (ht : t ∈ normalizedMaxDomain x t₀) :
    stateConstraint (normalizedMaxCurve x t₀ t) = stateConstraint x := by
  simpa only [normalizedMaxCurve_initial] using
    normalized_constraint_constant (convex_normalizedMaxDomain x t₀)
      (fun _ hu => hasDerivAt_normalizedMaxCurve hu) (initial_mem_normalizedMaxDomain x t₀) ht

end
end

section
noncomputable section
open BianchiIX
open Set Filter
open scoped Topology

private theorem BianchiIX.hasDerivAt_projectiveOriginalFlow_time {y : ProjectiveState} {t₀ t : ℝ}
    (hD : 0 < projectiveStateDenom y) (ht : t ∈ normalizedMaxDomain (fromProjectiveState y) t₀)
    (hA : 0 < 1 + normalizedMaxCurve (fromProjectiveState y) t₀ t 0) :
    HasDerivAt (projectiveOriginalFlow y t₀)
      (projectiveOriginalField (projectiveOriginalFlow y t₀ t)) t := by
  have hc : stateConstraint (normalizedMaxCurve (fromProjectiveState y) t₀ t) = 1 :=
    (normalizedMaxCurve_constraint ht).trans (fromProjectiveState_constraint (ne_of_gt hD))
  exact hasDerivAt_projectiveOriginalFlow (hasDerivAt_normalizedMaxCurve ht) (ne_of_gt hA) hc

end
end

/-- The projected actual initial-state derivative obeys the core variational equation. -/
theorem solution {y : ProjectiveState} {t₀ t : ℝ}
    (hD : 0 < projectiveStateDenom y) (ht : t ∈ normalizedMaxDomain (fromProjectiveState y) t₀)
    (hA : 0 < 1 + normalizedMaxCurve (fromProjectiveState y) t₀ t 0)
    (hV : 0 < projectiveOriginalFlow y t₀ t 2)
    (hd : coreClockFactor (coreRadius (projectiveOriginalFlow y t₀ t 0)
      (projectiveOriginalFlow y t₀ t 2)) (projectiveOriginalFlow y t₀ t 1)
        (projectiveOriginalFlow y t₀ t 3) ≠ 0) (w : ProjectiveState) :
    HasDerivAt (fun s => coreProjectedFlowVariation y t₀ s w)
      (coreOriginalClockRate (projectiveOriginalFlow y t₀ t) •
        (coreAngleJacobian (projectiveCoreAngle (projectiveOriginalFlow y t₀ t))
          (toCoreAngleState (projectiveOriginalFlow y t₀ t))).mulVec
            (coreProjectedFlowVariation y t₀ t w)) t := by
  have hc : stateConstraint (normalizedMaxCurve (fromProjectiveState y) t₀ t) = 1 :=
    (normalizedMaxCurve_constraint ht).trans (fromProjectiveState_constraint (ne_of_gt hD))
  exact hasDerivAt_coreClockProjection (hasDerivAt_projectiveOriginalFlow_time hD ht hA)
    (hasDerivAt_projectiveFlowDifferential_apply hD ht hA w) hV
    (ne_of_gt (toProjectiveState_denom_pos hA hc)) hd
