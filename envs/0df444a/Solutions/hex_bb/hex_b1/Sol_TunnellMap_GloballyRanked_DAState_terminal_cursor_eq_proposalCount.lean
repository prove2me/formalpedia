-- Prove2me | solution 1 for TunnellMap.GloballyRanked.DAState.terminal_cursor_eq_proposalCount
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T16:44:51.252802+00:00
-- url     : https://prove2.me/submissions/ab44a798-ceb3-454b-8ef0-47c20ca4dfa6

import Definitions.hex_1f.hex_7d.Def_TunnellMap_DeferredAcceptanceStability
import Definitions.hex_7a.hex_19.Def_TunnellMap_PreferenceListPosition
import Definitions.hex_9a.hex_86.Def_TunnellMap_MatchedOrder
import Definitions.hex_d1.hex_e0.Def_TunnellMap_DeferredAcceptanceAccounting
import Theorems.hex_d8.hex_73.Thm_TunnellMap_GloballyRanked_DAState_assigned_matchingOfTerminal
import Theorems.hex_63.hex_06.Thm_TunnellMap_GloballyRanked_DAState_matchingOfTerminal_apply
import Theorems.hex_a1.hex_e6.Thm_TunnellMap_GloballyRanked_finalPartner_mem_proposalTargets
import Theorems.hex_98.hex_7c.Thm_TunnellMap_GloballyRanked_get_preferenceIndex
import Theorems.hex_fd.hex_e1.Thm_TunnellMap_GloballyRanked_insertEquiv_at_left
import Theorems.hex_21.hex_72.Thm_TunnellMap_GloballyRanked_insertEquiv_symm_at_right
import Theorems.hex_63.hex_99.Thm_TunnellMap_GloballyRanked_length_preferenceList
import Theorems.hex_2f.hex_25.Thm_TunnellMap_GloballyRanked_mem_preferenceList
import Theorems.hex_4f.hex_c9.Thm_TunnellMap_GloballyRanked_preferenceList_nodup
import Theorems.hex_80.hex_83.Thm_TunnellMap_GloballyRanked_proposalCount_eq_preferenceIndex_add_one
attribute [local simp] TunnellMap.GloballyRanked.DAState.matchingOfTerminal_apply
attribute [local simp] TunnellMap.GloballyRanked.finalPartner_mem_proposalTargets
attribute [local simp] TunnellMap.GloballyRanked.get_preferenceIndex
attribute [local simp] TunnellMap.GloballyRanked.insertEquiv_at_left
attribute [local simp] TunnellMap.GloballyRanked.insertEquiv_symm_at_right
attribute [local simp] TunnellMap.GloballyRanked.length_preferenceList
attribute [local simp] TunnellMap.GloballyRanked.mem_preferenceList



set_option autoImplicit true
open TunnellMap
open TunnellMap.GloballyRanked
variable {K S T : Type*} [LinearOrder K] [Fintype S] [Fintype T]
  [DecidableEq S] [DecidableEq T]
open TunnellMap.GloballyRanked.DAState
variable (I : GloballyRanked K S T)
namespace TunnellMap.GloballyRanked.DAState
theorem _root_.solution
    (hcard : Fintype.card S = Fintype.card T)
    (st : I.DAState) (hv : st.Valid I) (hlast : st.AssignedLast I)
    (hqueue : st.queue = []) (s : S) :
    st.cursor s =
      I.proposalCount (matchingOfTerminal I hcard st hv hqueue) s := by
  let M := matchingOfTerminal I hcard st hv hqueue
  have hassigned : st.assigned s = some (M s) :=
    assigned_matchingOfTerminal I hcard st hv hqueue s
  obtain ⟨hpos, hlastGet⟩ := hlast s (M s) hassigned
  obtain ⟨hidx, hget⟩ := List.getElem?_eq_some_iff.mp hlastGet
  let j : Fin (I.preferenceList s).length := ⟨st.cursor s - 1, hidx⟩
  have hindex : I.preferenceIndex s (M s) = j := by
    apply (I.preferenceList_nodup s).injective_get
    calc
      (I.preferenceList s).get (I.preferenceIndex s (M s)) = M s :=
        I.get_preferenceIndex s (M s)
      _ = (I.preferenceList s).get j := hget.symm
  rw [I.proposalCount_eq_preferenceIndex_add_one M s, hindex]
  simp only [j]
  omega
end TunnellMap.GloballyRanked.DAState
