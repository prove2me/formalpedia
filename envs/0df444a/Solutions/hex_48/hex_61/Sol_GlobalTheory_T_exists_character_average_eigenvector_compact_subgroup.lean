-- Prove2me | solution 1 for GlobalTheory.T.exists_character_average_eigenvector_compact_subgroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:46:22.761358+00:00
-- url     : https://prove2.me/submissions/4e1362ef-059b-4b67-89ec-c10cb20b41ca

import Mathlib
import Definitions.hex_88.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCharacterAverageEigenvectorCompactSubgroup
import Definitions.hex_6a.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OrderedConst
import Definitions.hex_2c.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCharacterAverageEigenvectorCompactSubgroupStatement
import Theorems.hex_ad.hex_f7.Thm_GlobalTheory_PsType_avg_eig


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.PsType
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (G V : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V), IsSmooth π → ∀ (H : Set G) (θ : G → ℂ), Datum H θ → ∀ w : V, ∃ R : Finset G, (1 : G) ∈ R ∧ (∀ j ∈ R, j ∈ H) ∧ IsEig π H θ (∑ j ∈ R, (θ j)⁻¹ • π j w) := by
  first | exact @GlobalTheory.PsType.avg_eig | exact GlobalTheory.PsType.avg_eig | (intros; apply GlobalTheory.PsType.avg_eig <;> assumption)
end _root_.GlobalTheory.T
