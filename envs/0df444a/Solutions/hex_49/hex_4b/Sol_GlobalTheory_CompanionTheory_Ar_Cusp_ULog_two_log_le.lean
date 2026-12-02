-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.ULog.two_log_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:17:34.360621+00:00
-- url     : https://prove2.me/submissions/f67f9ded-9399-4eab-9116-ac87983124f6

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
theorem _root_.solution {K S l : ℝ} (hK : 1 ≤ K) (hS : 1 ≤ S) (hl : 0 < l) (h : 1 ≤ K * S * l ^ 2) :
    2 * max 0 (Real.log (1 / l)) ≤ Real.log K + Real.log S := by
  have hK0 : 0 < K := by linarith
  have hS0 : 0 < S := by linarith
  have h1 : 0 ≤ Real.log K := Real.log_nonneg hK
  have h2 : 0 ≤ Real.log S := Real.log_nonneg hS
  have h3 : 2 * Real.log (1 / l) ≤ Real.log K + Real.log S := by
    have e : 2 * Real.log (1 / l) = Real.log ((1 / l) ^ 2) := by
      rw [Real.log_pow]
      norm_num
    rw [e, ← Real.log_mul hK0.ne' hS0.ne']
    refine Real.log_le_log (by positivity) ?_
    rw [one_div, inv_pow, inv_le_iff_one_le_mul₀ (by positivity)]
    linarith
  rcases max_cases 0 (Real.log (1 / l)) with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> linarith
end GlobalTheory.CompanionTheory.Ar.Cusp.ULog
