-- Prove2me | solution 1 for GlobalTheory.T.lintegral_atlasMeasure_etale_pullback_lebesgue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:24:22.99658+00:00
-- url     : https://prove2.me/submissions/2d9adeca-c261-4c92-a6d1-8b9d92233e37

import Mathlib
import Definitions.hex_97.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralAtlasMeasureEtalePullbackLebesgue
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_96.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralAtlasMeasureEtalePullbackLebesgueStatement
import Theorems.hex_a8.hex_13.Thm_GlobalTheory_EtaleMeasure_lintegral_mu_etale
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (n : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] (ι La : Type) [AddCommGroup La] (A : WeightedAtlas n Y ι La), ∀ (U : Set Y) (z : Y → V n), Etale A U z → ∀ φ : Y → ℝ≥0∞, Measurable φ → ∫⁻ y in U, φ y ∂A.mu = ∫⁻ x : U, φ x * ENNReal.ofReal (A.nsq A.kap (jdet A z) x)⁻¹ ∂vol n (fun y : U => z y) := by
  first | exact @GlobalTheory.EtaleMeasure.lintegral_mu_etale | exact GlobalTheory.EtaleMeasure.lintegral_mu_etale | (intros; apply GlobalTheory.EtaleMeasure.lintegral_mu_etale <;> assumption)
end _root_.GlobalTheory.T
