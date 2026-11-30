-- Prove2me | solution 1 for Scott1982.InfoSys.ApproximableMap.entSet_empty_of_rel_bot_like
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T04:18:36.561516+00:00
-- url     : https://prove2.me/submissions/99410141-1e30-4d0c-bad1-79a883fa71e3

import Definitions.hex_01.hex_00.Def_Scott1982_Sum
import Definitions.hex_d7.hex_03.Def_Scott1982_Factoid33
import Definitions.hex_ca.hex_47.Def_Scott1982_Proposition53
import Definitions.hex_89.hex_21.Def_Scott1982_Proposition55
import Definitions.hex_c5.hex_6d.Def_Scott1982_Proposition64
import Theorems.hex_0c.hex_e0.Thm_Scott1982_InfoSys_ApproximableMap_subset_botElement_of_projections_empty
import Theorems.hex_56.hex_81.Thm_Scott1982_InfoSys_ApproximableMap_rel_iff_closure_le
import Theorems.hex_4a.hex_57.Thm_Scott1982_InfoSys_ApproximableMap_toElement_mono
import Theorems.hex_d7.hex_aa.Thm_Scott1982_InfoSys_con_empty
import Theorems.hex_bd.hex_f1.Thm_Scott1982_InfoSys_subset_closure


set_option autoImplicit true
open Scott1982
open Scott1982.Constructive
open Scott1982.InfoSys
variable {α β γ : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
variable (A : InfoSys α) (B : InfoSys β)
set_option linter.unusedSectionVars false
open Scott1982.InfoSys.ApproximableMap
variable {C : InfoSys γ}
namespace Scott1982.InfoSys.ApproximableMap
theorem _root_.solution (h : ApproximableMap (sumSystem A B) C)
    (hbot : h.toElement (sumSystem A B).botElement = C.botElement)
    {u : Finset (SumToken α β)} {s : Finset γ}
    (hu : SumCon A B u) (hs : s ∈ C.Con) (hl : lftFinset u = ∅) (hr : rhtFinset u = ∅)
    (hh : h.rel u s) : C.EntSet ∅ s := by
  have hsub := subset_botElement_of_projections_empty A B hl hr
  have hcl : (sumSystem A B).closure u hu ≤ (sumSystem A B).botElement := by
    intro p hp
    exact (sumSystem A B).botElement.closed u p hsub hp
  have hle : C.closure s hs ≤ C.botElement := by
    have := (h.rel_iff_closure_le hu hs).1 hh
    have := le_trans this (toElement_mono h hcl)
    rwa [hbot] at this
  intro Y hY
  have hY' : Y ∈ (C.closure s hs).carrier := C.subset_closure hs hY
  have hbotY : Y ∈ C.botElement.carrier := hle hY'
  exact C.ent_trans C.con_empty (C.con_sing C.bot)
    (fun _ hz => by
      have : _ = C.bot := Finset.mem_singleton.mp hz
      subst this; exact C.ent_bot C.con_empty)
    hbotY
end Scott1982.InfoSys.ApproximableMap
