-- Prove2me | solution 1 for GlobalTheory.T.heckeU_leftRepresentatives_level_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:37:45.135936+00:00
-- url     : https://prove2.me/submissions/46fad31f-cdb9-44d2-aafe-a9a7b696093d

import Mathlib
import Definitions.hex_74.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeULeftRepresentativesLevelChange
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
import Definitions.hex_d7.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeULeftRepresentativesLevelChangeStatement
import Theorems.hex_fc.hex_71.Thm_GlobalTheory_EisM_zrepU


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ L l : ℕ, l.Prime → (l ∣ L → LRep L (DU L l) (repU l)) ∧ (l ∣ L → LRep (L * l) {δ | δ ∈ DU L l ∧ ((L * l : ℕ) : ℤ) ∣ δ 1 0} (repU l)) := by
  first | exact @GlobalTheory.EisM.zrepU | exact GlobalTheory.EisM.zrepU | (intros; apply GlobalTheory.EisM.zrepU <;> assumption)
end _root_.GlobalTheory.T
