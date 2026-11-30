-- Prove2me | solution 2 for RuralPostman.NPC.theorem_rpp_np_complete
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-10-28T08:20:06.818605+00:00
-- url     : https://prove2.me/submissions/6429131b-f2e0-4085-bff0-5ef4d024df02

import Definitions.hex_27.hex_10.Def_RuralPostman_NPC_Instances
import Theorems.hex_c9.hex_ac.Thm_CookPvsNP_npComplete_of_polyReducible
import Theorems.hex_18.hex_c2.Thm_RuralPostman_NPC_urp_mem_NP
import Theorems.hex_76.hex_b1.Thm_RuralPostman_NPC_drp_mem_NP
import Theorems.hex_79.hex_cd.Thm_RuralPostman_NPC_uhc_polyReducible_urp
import Theorems.hex_e0.hex_02.Thm_RuralPostman_NPC_dhc_polyReducible_drp

open RuralPostman.NPC

theorem solution (hU : CookPvsNP.NPComplete uhcLang)
    (hD : CookPvsNP.NPComplete dhcLang) :
    CookPvsNP.NPComplete urpLang ∧ CookPvsNP.NPComplete drpLang :=
  ⟨CookPvsNP.npComplete_of_polyReducible uhcLang urpLang hU urp_mem_NP uhc_polyReducible_urp,
   CookPvsNP.npComplete_of_polyReducible dhcLang drpLang hD drp_mem_NP dhc_polyReducible_drp⟩
