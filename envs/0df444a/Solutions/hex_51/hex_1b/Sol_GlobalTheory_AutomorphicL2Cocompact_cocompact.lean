-- Prove2me | solution 1 for GlobalTheory.AutomorphicL2Cocompact.cocompact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:48:04.165996+00:00
-- url     : https://prove2.me/submissions/3170fa50-fc81-42a2-bcf0-2e21b84d0b7f

import Mathlib
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_3a.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactImageEqUniv
import Theorems.hex_7c.hex_d2.Thm_GlobalTheory_AutomorphicL2Cocompact_exists_compact_image_eq_univ
import Theorems.hex_5a.hex_35.Thm_GlobalTheory_AutomorphicL2Unitary_aestronglyMeasurable_quotMeasure_iff_lift
import Theorems.hex_e8.hex_2e.Thm_GlobalTheory_AutomorphicL2Unitary_quotMeasure_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.AutomorphicL2Unitary
open GlobalTheory GlobalTheory.AutomorphicL2Cocompact
namespace GlobalTheory.AutomorphicL2Cocompact
theorem _root_.solution : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [SecondCountableTopology G] [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (Γ : Subgroup G) [DiscreteTopology Γ] (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant], CompactSpace (Quot Γ) → IsFiniteMeasure (quotMeasure Γ μ) ∧ (∃ C : Set G, IsCompact C ∧ mk Γ '' C = Set.univ) ∧ ∀ φ : G → ℂ, LeftInv Γ φ → Continuous φ → MemL2Quotient Γ μ φ := by
  intro G _ _ _ _ _ _ _ _ Γ _ μ _ _ hc
  obtain ⟨C, hC, hCe⟩ := exists_compact_image_eq_univ Γ
  have hfin : IsFiniteMeasure (quotMeasure Γ μ) :=
    ⟨(quotMeasure_le MeasurableSet.univ hCe.ge).trans_lt hC.measure_lt_top⟩
  refine ⟨hfin, ⟨C, hC, hCe⟩, fun φ hφ hcont => ⟨hφ, ?_⟩⟩
  obtain ⟨B, hB⟩ := hC.exists_bound_of_continuousOn hcont.continuousOn
  refine MemLp.of_bound ?_ B (Filter.Eventually.of_forall fun q => ?_)
  · rw [aestronglyMeasurable_quotMeasure_iff_lift, hφ.lift_descend]
    exact hcont.aestronglyMeasurable
  · obtain ⟨x, hx, rfl⟩ := hCe.ge (Set.mem_univ q)
    rw [hφ.descend_mk]
    exact hB x hx
end GlobalTheory.AutomorphicL2Cocompact
