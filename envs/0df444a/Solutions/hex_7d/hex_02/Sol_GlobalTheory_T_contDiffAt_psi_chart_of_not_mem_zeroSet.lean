-- Prove2me | solution 1 for GlobalTheory.T.contDiffAt_psi_chart_of_not_mem_zeroSet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:05:06.771157+00:00
-- url     : https://prove2.me/submissions/f40fe3f7-e4bd-487a-95e5-bd64eccbf7b8

import Mathlib
import Definitions.hex_6e.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtPsiOfNotMemZeroSet
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_96.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtPsiOfNotMemZeroSetStatement
import Theorems.hex_0f.hex_7b.Thm_GlobalTheory_OTY_contDiffAt_psi_of_notMem_zeroSet
import Theorems.hex_b9.hex_57.Thm_ReciprocityTheory_L2DbarEstimates_F_psi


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
theorem _root_.solution : ∀ (n : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] (ι La : Type) [AddCommGroup La] (A : WeightedAtlas n Y ι La), ∀ (L : La) (s : Fin n → ι → Y → ℂ), (∀ k, A.IsSec L (s k)) → ∀ y, y ∉ A.zeroSet s → ∀ i, y ∈ (A.chart i).source → ContDiffAt ℝ ∞ (psi A L s ∘ (A.chart i).symm) (A.chart i y) := by
  first | exact @GlobalTheory.OTY.contDiffAt_psi_of_notMem_zeroSet | exact GlobalTheory.OTY.contDiffAt_psi_of_notMem_zeroSet | (intros; apply GlobalTheory.OTY.contDiffAt_psi_of_notMem_zeroSet <;> assumption)
end _root_.GlobalTheory.T
