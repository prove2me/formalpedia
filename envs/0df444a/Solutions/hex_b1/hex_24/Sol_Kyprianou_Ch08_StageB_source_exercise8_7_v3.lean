-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_exercise8_7_v3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:26:02.170977+00:00
-- url     : https://prove2.me/submissions/d63d465e-7faf-442b-9c4d-eb557e996714
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_83.hex_fa.Def_Kyprianou_Ch08_Exercise87And89AndGOUDrift_v3
import Theorems.hex_af.hex_75.Thm_Kyprianou_Ch08_StageB_part_exercise8_7_i_v2
import Theorems.hex_8e.hex_f0.Thm_Kyprianou_Ch08_StageB_part_exercise8_7_ii_v2
import Theorems.hex_82.hex_64.Thm_Kyprianou_Ch08_StageB_part_exercise8_7_iii_v2
import Theorems.hex_0f.hex_d1.Thm_Kyprianou_Ch08_StageB_part_exercise8_7_iv_v3
set_option autoImplicit false
open Kyprianou.Ch08.StageB

theorem solution : sourceCertificate_exercise8_7_v3 := by
  exact ⟨Kyprianou.Ch08.StageB.part_exercise8_7_i_v2,
    Kyprianou.Ch08.StageB.part_exercise8_7_ii_v2,
    Kyprianou.Ch08.StageB.part_exercise8_7_iii_v2,
    Kyprianou.Ch08.StageB.part_exercise8_7_iv_v3⟩
