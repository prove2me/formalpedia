-- Prove2me | solution 1 for GTWSched.NPC.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-10-27T07:04:36.60969+00:00
-- url     : https://prove2.me/submissions/15863057-d225-4c51-b8aa-49d5999c98a4

import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_2f.hex_84.Def_ProjSchedTW_Complexity_Encoding
import Definitions.hex_7d.hex_eb.Def_GTWSched_NPC_Schedules
import Definitions.hex_c8.hex_d1.Def_GTWSched_NPC_Problems
import Theorems.hex_c9.hex_ac.Thm_CookPvsNP_npComplete_of_polyReducible
import Theorems.hex_59.hex_f8.Thm_GTWSched_NPC_lemma_1
import Theorems.hex_39.hex_e5.Thm_GTWSched_NPC_td_mem_NP
import Theorems.hex_80.hex_c6.Thm_GTWSched_NPC_evenOdd_polyReducible_td

set_option autoImplicit false

open CookPvsNP ProjSchedTW.Complexity GTWSched.NPC

theorem solution (hP : NPComplete positivePartitionLang) : NPComplete tdLang :=
  npComplete_of_polyReducible evenOddLang tdLang
    (lemma_1 hP) td_mem_NP evenOdd_polyReducible_td
