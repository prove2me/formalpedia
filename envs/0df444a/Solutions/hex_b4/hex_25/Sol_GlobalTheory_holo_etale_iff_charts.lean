-- Prove2me | solution 1 for GlobalTheory.holo_etale_iff_charts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:13:03.6073+00:00
-- url     : https://prove2.me/submissions/9d6f9715-0b1f-47d7-a3f5-042a9d194053

import Mathlib
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_15.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleHolomorphicIffChartHolomorphicStatement
import Definitions.hex_2c.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HoloEtaleIffCharts
import Theorems.hex_6d.hex_57.Thm_GlobalTheory_T_etale_holomorphic_iff_chart_holomorphic
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero



set_option autoImplicit false
open MeasureTheory Filter Topology Metric ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y GlobalTheory.OTY GlobalTheory.Published.L2Extension
open scoped ENNReal ContDiff
namespace GlobalTheory
theorem _root_.solution : ∀ (n : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] (ι La : Type) [AddCommGroup La] (A : WeightedAtlas n Y ι La), ∀ (U : Set Y) (z : Y → V n), Etale A U z → ∀ u : Y → ℂ, (Holo n (fun y : U => z y) (fun y : U => u y) ↔ ∀ i, DifferentiableOn ℂ (u ∘ (A.chart i).symm) ((A.chart i).target ∩ (A.chart i).symm ⁻¹' U)) := by
  intro n Y _ _ _ _ _ ι La _ A U z hz u
  have h := GlobalTheory.T.etale_holomorphic_iff_chart_holomorphic n Y ι La A U z hz Set.univ u isOpen_univ
  simp only [Set.preimage_univ, Set.inter_univ] at h
  exact h
end GlobalTheory
