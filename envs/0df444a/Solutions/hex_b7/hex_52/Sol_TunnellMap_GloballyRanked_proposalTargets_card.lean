-- Prove2me | solution 1 for TunnellMap.GloballyRanked.proposalTargets_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T14:06:35.844456+00:00
-- url     : https://prove2.me/submissions/87e1f27b-5abf-45ad-8ebc-d8bf8585890b

import Definitions.hex_42.hex_33.Def_TunnellMap_GloballyRankedExistence
import Definitions.hex_a5.hex_f4.Def_TunnellMap_Parking
import Definitions.hex_a9.hex_37.Def_TunnellMap_DeferredAcceptance
import Theorems.hex_a1.hex_e6.Thm_TunnellMap_GloballyRanked_finalPartner_mem_proposalTargets
import Theorems.hex_a4.hex_90.Thm_TunnellMap_GloballyRanked_finalPartner_not_mem_preferredTargets
import Theorems.hex_fd.hex_e1.Thm_TunnellMap_GloballyRanked_insertEquiv_at_left
import Theorems.hex_21.hex_72.Thm_TunnellMap_GloballyRanked_insertEquiv_symm_at_right
attribute [local simp] TunnellMap.GloballyRanked.insertEquiv_at_left
attribute [local simp] TunnellMap.GloballyRanked.insertEquiv_symm_at_right


attribute [local simp] TunnellMap.GloballyRanked.finalPartner_mem_proposalTargets

set_option autoImplicit true
open TunnellMap
open TunnellMap.GloballyRanked
variable {K S T : Type*} [LinearOrder K]
variable [Fintype S] [Fintype T] [DecidableEq S] [DecidableEq T]
namespace TunnellMap.GloballyRanked
theorem _root_.solution (I : GloballyRanked K S T)
    (M : S ≃ T) (s : S) :
    (I.proposalTargets M s).card = I.proposalCount M s := by
  simp [proposalTargets, proposalCount, I.finalPartner_not_mem_preferredTargets M s]
end TunnellMap.GloballyRanked
