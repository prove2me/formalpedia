-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.RelSym.commutator_sup_normal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T18:47:13.595684+00:00
-- url     : https://prove2.me/submissions/97303b05-e324-45f1-8994-0db8c3cfb23f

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
open scoped commutatorElement
variable {G : Type*} [Group G]
namespace GlobalTheory.CompanionTheory.RelSym
theorem _root_.solution {C H H' : Subgroup G} [C.Normal] (h : ⁅H, H⁆ ≤ H' ⊔ C) :
    ⁅H ⊔ C, H ⊔ C⁆ ≤ H' ⊔ C := by
  have hk : (QuotientGroup.mk' C).ker = C := QuotientGroup.ker_mk' C
  have hC : C.map (QuotientGroup.mk' C) = ⊥ := by
    rw [Subgroup.map_eq_bot_iff, hk]
  have e : (H' ⊔ C) = (H'.map (QuotientGroup.mk' C)).comap (QuotientGroup.mk' C) := by
    rw [Subgroup.comap_map_eq, hk]
  rw [e, ← Subgroup.map_le_iff_le_comap, Subgroup.map_commutator, Subgroup.map_sup, hC, sup_bot_eq,
    ← Subgroup.map_commutator]
  rw [e, ← Subgroup.map_le_iff_le_comap] at h
  exact h
end GlobalTheory.CompanionTheory.RelSym
