-- Prove2me | solution 1 for GlobalTheory.weight_ge_of_nonpos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:55:44.531875+00:00
-- url     : https://prove2.me/submissions/5ef1e30d-9ddc-4797-ad4c-22e736fea16c

import Mathlib
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_e5.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalHolomorphicExtensionNearZerosStatement
import Definitions.hex_64.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothCutoffSlopeThreeQuartersStatement
import Definitions.hex_19.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableNsqExtendAndPsiStatement
import Definitions.hex_db.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedEstimateEtalePartManifoldStatement
import Definitions.hex_80.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtensionAcrossHypersurfaceValuesAtZerosStatement
import Definitions.hex_0a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralSublevelTailLeOfFiniteStatement
import Definitions.hex_bc.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureComplNonvanishingSetEqZeroOfDenseStatement
import Definitions.hex_85.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_L2ExtensionEtaleCoordinatesFiniteZeros

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Metric ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y GlobalTheory.OTY GlobalTheory.Published.L2Extension
open scoped ENNReal ContDiff
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (δ t : ℝ) (hδ : 0 < δ) (ht : t ≤ 0) :
    min 1 (1 / (2 * δ ^ 2)) ≤ 1 / (1 + (δ * t) ^ 2) * Real.exp (-t) := by
  have hc1 : min 1 (1 / (2 * δ ^ 2)) ≤ 1 := min_le_left _ _
  have hc2 : min 1 (1 / (2 * δ ^ 2)) ≤ 1 / (2 * δ ^ 2) := min_le_right _ _
  have hcd : min 1 (1 / (2 * δ ^ 2)) * δ ^ 2 ≤ 1 / 2 := by
    calc min 1 (1 / (2 * δ ^ 2)) * δ ^ 2 ≤ 1 / (2 * δ ^ 2) * δ ^ 2 :=
          mul_le_mul_of_nonneg_right hc2 (sq_nonneg δ)
      _ = 1 / 2 := by field_simp
  have hexp : 1 + (-t) + (-t) ^ 2 / 2 ≤ Real.exp (-t) := Real.quadratic_le_exp_of_nonneg (by linarith)
  have hpos : 0 < 1 + (δ * t) ^ 2 := by positivity
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hpos]
  nlinarith [mul_le_mul_of_nonneg_right hcd (sq_nonneg t)]
end GlobalTheory
