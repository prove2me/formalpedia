-- Prove2me | solution 1 for GlobalTheory.T.finSum_smoothSection_dbarEnergy_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T04:49:41.009884+00:00
-- url     : https://prove2.me/submissions/865dde8e-9580-4cc4-a045-3e7a1f3d0c25

import Mathlib
import Definitions.hex_ff.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinSumSmoothSectionDbarEnergyLe
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_7d.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinSumSmoothSectionDbarEnergyLeStatement
import Theorems.hex_2b.hex_35.Thm_GlobalTheory_OTY_isSSec_finset_sum_and_n1_le_card_mul_sum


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
theorem _root_.solution : ∀ (n : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] (ι La : Type) [AddCommGroup La] (A : WeightedAtlas n Y ι La), ∀ (C : Cover A) (la : La) (T : Finset Y) (F : Y → ι → Y → ℂ), (∀ P ∈ T, A.IsSSec (A.kap + la) (F P)) → A.IsSSec (A.kap + la) (fun i y => ∑ P ∈ T, F P i y) ∧ n1 C la (fun i y => ∑ P ∈ T, F P i y) ≤ (T.card : ℝ≥0∞) * ∑ P ∈ T, n1 C la (F P) := by
  first | exact @GlobalTheory.OTY.isSSec_finset_sum_and_n1_le_card_mul_sum | exact GlobalTheory.OTY.isSSec_finset_sum_and_n1_le_card_mul_sum | (intros; apply GlobalTheory.OTY.isSSec_finset_sum_and_n1_le_card_mul_sum <;> assumption)
end _root_.GlobalTheory.T
