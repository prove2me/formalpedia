-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Small.Free.rpow_third_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:04:09.725983+00:00
-- url     : https://prove2.me/submissions/4f8e0810-3d3c-4fdc-a0ab-cbc2f60fa163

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
theorem _root_.solution {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) :
    Real.exp (-(s ^ 2)⁻¹) ^ ((1 : ℝ) / 3) ≤ 3 * s := by
  rw [← Real.exp_mul]
  have hx : 0 < (s ^ 2)⁻¹ / 3 := by positivity
  have h1 : -(s ^ 2)⁻¹ * ((1 : ℝ) / 3) = -((s ^ 2)⁻¹ / 3) := by ring
  rw [h1, Real.exp_neg]
  have h2 : (s ^ 2)⁻¹ / 3 ≤ Real.exp ((s ^ 2)⁻¹ / 3) := by
    linarith [Real.add_one_le_exp ((s ^ 2)⁻¹ / 3)]
  have h3 : (Real.exp ((s ^ 2)⁻¹ / 3))⁻¹ ≤ ((s ^ 2)⁻¹ / 3)⁻¹ := inv_anti₀ hx h2
  have h4 : ((s ^ 2)⁻¹ / 3)⁻¹ = 3 * s ^ 2 := by
    field_simp
  rw [h4] at h3
  nlinarith
end GlobalTheory.CompanionTheory.Ar.Small.Free
