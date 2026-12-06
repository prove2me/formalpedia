-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.RelSym.commutator_le_of_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T18:45:45.86889+00:00
-- url     : https://prove2.me/submissions/dc883df9-f360-407a-a3bd-ea62fa69a7c3

import Mathlib
import Definitions.hex_2e.hex_cb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_LocalGlobalOfIwahori
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_8c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsTameGenAtOfValuationSubring
import Definitions.hex_5c.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_WildPro
import Definitions.hex_fd.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelationSymmetry

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RelSym
variable {G : Type*} [Group G]
namespace GlobalTheory.CompanionTheory.RelSym
theorem _root_.solution {N : Subgroup G} [N.Normal] {X Y : Subgroup G} :
    ⁅X, Y⁆ ≤ N ↔ X.map (QuotientGroup.mk' N) ≤
      Subgroup.centralizer (Y.map (QuotientGroup.mk' N) : Subgroup (G ⧸ N)) := by
  rw [← Subgroup.commutator_eq_bot_iff_le_centralizer, ← Subgroup.map_commutator,
    Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
end GlobalTheory.CompanionTheory.RelSym
