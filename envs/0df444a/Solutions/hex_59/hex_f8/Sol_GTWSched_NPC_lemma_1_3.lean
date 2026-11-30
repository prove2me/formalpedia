-- Prove2me | solution 3 for GTWSched.NPC.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-10-31T13:13:53.979788+00:00
-- url     : https://prove2.me/submissions/2a8579f5-d677-436e-83b5-764a9fe012f5

import Mathlib
import Definitions.hex_7c.hex_6b.Def_CookPvsNP_defs
import Definitions.hex_2f.hex_84.Def_ProjSchedTW_Complexity_Encoding
import Definitions.hex_7d.hex_eb.Def_GTWSched_NPC_Schedules
import Definitions.hex_c8.hex_d1.Def_GTWSched_NPC_Problems
import Theorems.hex_c9.hex_ac.Thm_CookPvsNP_npComplete_of_polyReducible
import Theorems.hex_1d.hex_14.Thm_GTWSched_NPC_evenOdd_mem_NP
import Theorems.hex_bd.hex_2b.Thm_GTWSched_NPC_positivePartition_polyReducible_evenOdd

open GTWSched.NPC CookPvsNP ProjSchedTW.Complexity

theorem solution (hP : NPComplete positivePartitionLang) : NPComplete evenOddLang :=
  npComplete_of_polyReducible positivePartitionLang evenOddLang hP evenOdd_mem_NP
    positivePartition_polyReducible_evenOdd
