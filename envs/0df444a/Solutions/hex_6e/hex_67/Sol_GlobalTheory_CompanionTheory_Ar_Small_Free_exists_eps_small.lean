-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Small.Free.exists_eps_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:14:48.099744+00:00
-- url     : https://prove2.me/submissions/036306ab-a83d-454e-9c5e-b094684613ca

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
import Theorems.hex_52.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_Small_Free_epsT_scale
import Theorems.hex_f5.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_ProjTopology_continuous_iff_987b241a3e2f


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
theorem _root_.solution (A C δ : ℝ) (hA : 0 ≤ A) (hδ : 0 < δ) :
    ∃ s₁ : ℝ, 0 < s₁ ∧ ∀ s, 0 < s → s ≤ s₁ → A * |epsT C (Real.exp (-(s ^ 2)⁻¹))| ≤ δ * s := by
  set B : ℝ := 2 * A * |C| with hB
  have hB0 : 0 ≤ B := by positivity
  have hη : 0 < δ / (B + 1) := by positivity
  obtain ⟨d, hd, hd'⟩ := Metric.continuous_iff.1 Real.continuous_mul_log 0 _ hη
  refine ⟨d / 2, by positivity, fun s hs hsd => ?_⟩
  have h1 := hd' s (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hs]
    linarith)
  rw [Real.dist_eq, zero_mul, sub_zero] at h1
  rw [epsT_scale C hs]
  have h2 : |C * (-2 * Real.log s) * s ^ 2| = 2 * |C| * |s * Real.log s| * s := by
    rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos hs, abs_of_pos (by positivity : 0 < s ^ 2)]
    ring
  rw [h2]
  have h3 : B * |s * Real.log s| ≤ δ := by
    have h4 : (B + 1) * |s * Real.log s| ≤ δ := by
      have := (lt_div_iff₀' (by positivity : 0 < B + 1)).1 h1
      exact this.le
    nlinarith [abs_nonneg (s * Real.log s)]
  have h5 : A * (2 * |C| * |s * Real.log s| * s) = (B * |s * Real.log s|) * s := by
    rw [hB]; ring
  rw [h5]
  exact mul_le_mul_of_nonneg_right h3 hs.le
end GlobalTheory.CompanionTheory.Ar.Small.Free
