-- Prove2me | solution 1 for Kyprianou.Ch09.stageC_exercise_9_1_v2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T19:21:32.194518+00:00
-- url     : https://prove2.me/submissions/07e87e52-4f19-4fb1-8da2-9444d921c05b
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_2b.hex_98.Def_Kyprianou_Ch09_ClockCorrectedProps
import Theorems.hex_9f.hex_dc.Thm_Kyprianou_Ch09_stageC_part_exercise_9_1_i_v2
import Theorems.hex_1b.hex_79.Thm_Kyprianou_Ch09_stageC_part_exercise_9_1_ii_v2
import Theorems.hex_63.hex_39.Thm_Kyprianou_Ch09_stageC_part_exercise_9_1_iii_v2
open Kyprianou.Ch09
set_option autoImplicit false

theorem solution : exercise9_1V2 :=
  ⟨stageC_part_exercise_9_1_i_v2,
    stageC_part_exercise_9_1_ii_v2,
    stageC_part_exercise_9_1_iii_v2⟩
