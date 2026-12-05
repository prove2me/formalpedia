-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_exercise8_9_v3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:26:02.213746+00:00
-- url     : https://prove2.me/submissions/f06fb256-4388-4ff7-9727-f7702762a59f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_83.hex_fa.Def_Kyprianou_Ch08_Exercise87And89AndGOUDrift_v3
import Theorems.hex_61.hex_d7.Thm_Kyprianou_Ch08_StageB_part_exercise8_9_i_v2
import Theorems.hex_41.hex_05.Thm_Kyprianou_Ch08_StageB_part_exercise8_9_ii_v3
import Theorems.hex_1c.hex_d5.Thm_Kyprianou_Ch08_StageB_part_exercise8_9_iii_v3
set_option autoImplicit false
open Kyprianou.Ch08.StageB

theorem solution : sourceCertificate_exercise8_9_v3 := by
  exact ⟨Kyprianou.Ch08.StageB.part_exercise8_9_i_v2,
    Kyprianou.Ch08.StageB.part_exercise8_9_ii_v3,
    Kyprianou.Ch08.StageB.part_exercise8_9_iii_v3⟩
