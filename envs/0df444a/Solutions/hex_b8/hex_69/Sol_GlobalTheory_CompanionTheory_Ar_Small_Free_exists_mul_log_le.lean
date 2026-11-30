-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Small.Free.exists_mul_log_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:05:27.175674+00:00
-- url     : https://prove2.me/submissions/7ad1d7d0-b42d-4263-885e-a9b7325c7d0d

import Mathlib
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_db.hex_23.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TowerOrigin
import Definitions.hex_fa.hex_08.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SumFundCoMulSumIic
import Definitions.hex_26.hex_39.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_GenericComplexPoint
import Definitions.hex_19.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RootOriginWeightIdentityStatement
import Definitions.hex_f0.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RootOriginDegreeCountStatement
import Definitions.hex_2b.hex_38.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RootOriginDegreeCountAltBis
import Definitions.hex_7c.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RootOriginWeightComparisonStatement
import Definitions.hex_c7.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RootOriginWeightComparisonShiftStatement
import Definitions.hex_0f.hex_48.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RootOriginMultiplicityBoundStatement
import Definitions.hex_e6.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalMultihomogQuotientExistsStatement
import Definitions.hex_5d.hex_83.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginWeightFree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small
open ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.Small.Fund
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Small GlobalTheory.CompanionTheory.Ar.Small.Free
namespace GlobalTheory.CompanionTheory.Ar.Small.Free
theorem _root_.solution (M ε : ℝ) (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ K : ℝ, ∀ r : ℝ, 0 < r → M * Real.log r ≤ ε / 2 * r + K := by
  set η : ℝ := ε / (2 * (M + 1)) with hη
  have hη0 : 0 < η := by positivity
  refine ⟨M * (-Real.log η), fun r hr => ?_⟩
  have h1 : Real.log (η * r) ≤ η * r - 1 := Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_mul hη0.ne' hr.ne'] at h1
  have h2 : Real.log r ≤ η * r - Real.log η := by linarith
  have h3 : M * η ≤ ε / 2 := by
    rw [hη]
    have : M * (ε / (2 * (M + 1))) = ε / 2 * (M / (M + 1)) := by
      field_simp
    rw [this]
    have h4 : M / (M + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    nlinarith
  have h5 := mul_le_mul_of_nonneg_left h2 hM
  have h6 := mul_le_mul_of_nonneg_right h3 hr.le
  nlinarith
end GlobalTheory.CompanionTheory.Ar.Small.Free
