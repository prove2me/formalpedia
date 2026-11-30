-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SliceRegMassContinuous_coef_bound_7127bf50b4a6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:52:30.727844+00:00
-- url     : https://prove2.me/submissions/fe019b68-2a25-45d9-b43f-3f4c9fedfcca

import Mathlib
import Definitions.hex_e7.hex_b2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceRegMassContinuous
import Definitions.hex_62.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceCutOffLimit
import Definitions.hex_0c.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceMassFinite
import Definitions.hex_b5.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSheetFormCompare
import Definitions.hex_75.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceIdeal
import Definitions.hex_46.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceCutChain
import Definitions.hex_91.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffDominated
import Definitions.hex_92.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_GraphChartEventuallyEqSheet
import Definitions.hex_70.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_LogIntegrableOnOfLogIntegrable
import Definitions.hex_15.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceRegMassContinuous

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.SliceRegMassContinuous
variable {n : ℕ}
namespace GroundTheory.Heights₂.Heights.SliceRegMassContinuous
theorem _root_.solution {t ε δ : ℝ} (ht : 0 ≤ t) (hδ : 0 < δ) (hδε : δ ≤ ε) :
    |coefA t ε| ≤ δ⁻¹ ∧ |coefB t ε| ≤ (δ ^ 2)⁻¹ := by
  have hp : 0 < t + ε := by linarith
  have hi : (t + ε)⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ (by linarith)
  have ha : (t + ε)⁻¹ * (t + ε) = 1 := inv_mul_cancel₀ hp.ne'
  have ha0 : 0 ≤ (t + ε)⁻¹ := inv_nonneg.mpr hp.le
  have hsq : ((t + ε) ^ 2)⁻¹ = (t + ε)⁻¹ ^ 2 := (inv_pow _ _).symm
  have hδi : 0 ≤ δ⁻¹ := inv_nonneg.mpr hδ.le
  unfold coefA coefB
  rw [hsq, abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), ← inv_pow]
  constructor
  · nlinarith [mul_nonneg ht ha0]
  · nlinarith [pow_le_pow_left₀ ha0 hi 2]
end GroundTheory.Heights₂.Heights.SliceRegMassContinuous
