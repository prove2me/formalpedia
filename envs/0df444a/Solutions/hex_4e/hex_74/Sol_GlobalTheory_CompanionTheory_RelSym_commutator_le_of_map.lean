-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RelSym.commutator_le_of_map
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:55:31.209667+00:00
-- url     : https://prove2.me/submissions/8b8b17a4-27bc-4302-93ad-a67113f1cded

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
theorem solution {N : Subgroup G} [N.Normal] {X Y : Subgroup G} :
    ⁅X, Y⁆ ≤ N ↔ X.map (QuotientGroup.mk' N) ≤
      Subgroup.centralizer (Y.map (QuotientGroup.mk' N) : Subgroup (G ⧸ N)) := by
  rw [← Subgroup.commutator_eq_bot_iff_le_centralizer, ← Subgroup.map_commutator,
    Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
