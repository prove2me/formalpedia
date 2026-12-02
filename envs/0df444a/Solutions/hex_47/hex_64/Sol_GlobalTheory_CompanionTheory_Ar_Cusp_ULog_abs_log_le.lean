-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.ULog.abs_log_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:17:17.743423+00:00
-- url     : https://prove2.me/submissions/72698e25-3115-4fb9-8fdd-04324fc39ddd

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_50.hex_cf.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SiegelOfRiemann
import Definitions.hex_35.hex_04.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogPeriodsSubframeDetBounds
import Definitions.hex_ab.hex_65.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FirstMinimumAndCuspWeightBoundsStatement
import Definitions.hex_0f.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SymplecticPolydiscPeriodBasis
import Definitions.hex_d8.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_Assembly
import Definitions.hex_bb.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PRiemannExtensionSlices
import Definitions.hex_27.hex_fc.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PPuncturedExpOrder
import Definitions.hex_d2.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PLogCoverDescent
import Definitions.hex_b2.hex_24.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RiemannFormLowerBoundNearCusp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.Regular
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.ULog
namespace GlobalTheory.CompanionTheory.Ar.Cusp.ULog
theorem _root_.solution {K S d : ℝ} {N : ℕ} (hS : 1 ≤ S) (hd : d ≤ K) (hd2 : 1 ≤ K * S ^ N * d)
    (hK : 1 ≤ K) : |Real.log d| ≤ (Real.log K + N) * (1 + Real.log S) := by
  have hK0 : 0 < K := by linarith
  have hS0 : 0 < S := by linarith
  have hSN : 0 < S ^ N := by positivity
  have hd0 : 0 < d := by
    by_contra hcon
    have h : d ≤ 0 := not_lt.1 hcon
    have : K * S ^ N * d ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h
    linarith
  have h1 : 0 ≤ Real.log K := Real.log_nonneg hK
  have h2 : 0 ≤ Real.log S := Real.log_nonneg hS
  have hup : Real.log d ≤ Real.log K := Real.log_le_log hd0 hd
  have hlow : 0 ≤ Real.log K + N * Real.log S + Real.log d := by
    have := Real.log_nonneg hd2
    rwa [Real.log_mul (by positivity) hd0.ne', Real.log_mul hK0.ne' hSN.ne', Real.log_pow] at this
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg h1 h2, mul_nonneg hN h2]
  · nlinarith [mul_nonneg h1 h2, mul_nonneg hN h2]
end GlobalTheory.CompanionTheory.Ar.Cusp.ULog
