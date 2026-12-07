-- Prove2me | solution 2 for GlobalTheory.GaussPairing.pairForm_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:41:27.96432+00:00
-- url     : https://prove2.me/submissions/db499d03-be3d-4210-a5a4-9e2454a8921e

import Mathlib
import Definitions.hex_0f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairInfApply
import Definitions.hex_41.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GaussianPairingIntegralContDiffNeZeroDiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.GaussPairing
open Metric Filter Topology
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
variable [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]
omit [MeasurableSpace V] [BorelSpace V]
theorem solution (M : ℝ → V →ₗ[ℝ] V →ₗ[ℝ] ℂ) (p : ℝ × ℝ) (x y : V) :
    pairForm M p x y = M p.1 x y + starRingEnd ℂ (M p.2 x y) := by 
  rfl
