-- Prove2me | solution 1 for GTWSched.NPC.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-10-27T07:04:35.893486+00:00
-- url     : https://prove2.me/submissions/1b716048-2aec-4d59-a034-6f506757055d

import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_2f.hex_84.Def_ProjSchedTW_Complexity_Encoding
import Definitions.hex_7d.hex_eb.Def_GTWSched_NPC_Schedules
import Definitions.hex_c8.hex_d1.Def_GTWSched_NPC_Problems
import Theorems.hex_c9.hex_ac.Thm_CookPvsNP_npComplete_of_polyReducible
import Theorems.hex_1d.hex_14.Thm_GTWSched_NPC_evenOdd_mem_NP
import Theorems.hex_bd.hex_2b.Thm_GTWSched_NPC_positivePartition_polyReducible_evenOdd

set_option autoImplicit false

open CookPvsNP ProjSchedTW.Complexity GTWSched.NPC

theorem solution (hP : NPComplete positivePartitionLang) : NPComplete evenOddLang :=
  npComplete_of_polyReducible positivePartitionLang evenOddLang
    hP evenOdd_mem_NP positivePartition_polyReducible_evenOdd
