-- Prove2me | solution 1 for GlobalTheory.T.etale_holomorphic_iff_chart_holomorphic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T18:07:11.920226+00:00
-- url     : https://prove2.me/submissions/14f6c885-5324-47b3-8c5f-bcbfc5066e4e

import Mathlib
import Definitions.hex_5e.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleHolomorphicIffChartHolomorphic
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_15.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleHolomorphicIffChartHolomorphicStatement
import Theorems.hex_25.hex_6b.Thm_GlobalTheory_OTY_holo_etale_iff_holo_chart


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
theorem _root_.solution : ∀ (n : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] (ι La : Type) [AddCommGroup La] (A : WeightedAtlas n Y ι La), ∀ (U : Set Y) (z : Y → V n), Etale A U z → ∀ (Ω : Set Y) (u : Y → ℂ), IsOpen Ω → ((∀ e : OpenPartialHomeomorph U (V n), IsChart n (fun y : U => z y) e → DifferentiableOn ℂ ((fun y : U => u y) ∘ e.symm) (e.target ∩ e.symm ⁻¹' (Subtype.val ⁻¹' Ω))) ↔ ∀ i, DifferentiableOn ℂ (u ∘ (A.chart i).symm) ((A.chart i).target ∩ (A.chart i).symm ⁻¹' (U ∩ Ω))) := by
  first | exact @GlobalTheory.OTY.holo_etale_iff_holo_chart | exact GlobalTheory.OTY.holo_etale_iff_holo_chart | (intros; apply GlobalTheory.OTY.holo_etale_iff_holo_chart <;> assumption)
end _root_.GlobalTheory.T
