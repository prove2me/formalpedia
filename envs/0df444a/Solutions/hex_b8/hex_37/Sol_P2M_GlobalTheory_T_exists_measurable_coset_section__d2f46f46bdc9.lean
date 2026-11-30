-- Prove2me | solution 1 for P2M_GlobalTheory_T_exists_measurable_coset_section__d2f46f46bdc9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T23:39:34.096486+00:00
-- url     : https://prove2.me/submissions/4356202d-b94b-4f95-afe5-a97b7a9bd223

import Mathlib
import Definitions.hex_76.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMeasurableCosetSection
import Definitions.hex_2b.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsMeasurableCosetSectionStatement
import Theorems.hex_fe.hex_b7.Thm_GlobalTheory_exists_measurable_coset_section


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G] [MeasurableSpace G] [BorelSpace G] (L : Subgroup G), IsClosed (L : Set G) → ∃ σ : G → G, Measurable σ ∧ (∀ x, σ x * x⁻¹ ∈ L) ∧ ∀ l ∈ L, ∀ x, σ (l * x) = σ x := by
  first | exact @GlobalTheory.exists_measurable_coset_section | exact GlobalTheory.exists_measurable_coset_section | (intros; apply GlobalTheory.exists_measurable_coset_section <;> assumption)
end _root_.GlobalTheory.T
