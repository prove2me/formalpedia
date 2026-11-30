-- Prove2me | solution 2 for GTWSched.NPC.theorem_1
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-10-28T08:18:43.752012+00:00
-- url     : https://prove2.me/submissions/e60db386-e3f4-4412-b30b-5e54d6714955

import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_2f.hex_84.Def_ProjSchedTW_Complexity_Encoding
import Definitions.hex_7d.hex_eb.Def_GTWSched_NPC_Schedules
import Definitions.hex_c8.hex_d1.Def_GTWSched_NPC_Problems
import Theorems.hex_c9.hex_ac.Thm_CookPvsNP_npComplete_of_polyReducible
import Theorems.hex_59.hex_f8.Thm_GTWSched_NPC_lemma_1
import Theorems.hex_39.hex_e5.Thm_GTWSched_NPC_td_mem_NP
import Theorems.hex_80.hex_c6.Thm_GTWSched_NPC_evenOdd_polyReducible_td

open CookPvsNP ProjSchedTW.Complexity GTWSched.NPC

/-- THEOREM 1, p. 336, relative to the NP-completeness of PARTITION: the total discrepancy problem
is NP-complete. -/
theorem solution (hP : NPComplete positivePartitionLang) : NPComplete tdLang :=
  npComplete_of_polyReducible evenOddLang tdLang (lemma_1 hP)
    td_mem_NP evenOdd_polyReducible_td
