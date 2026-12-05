-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_exercise8_3_v3
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:24:37.641893+00:00
-- url     : https://prove2.me/submissions/6f6e4d1b-c596-4340-a434-6912e4a8add4

import Definitions.hex_b6.hex_d9.Def_Kyprianou_Ch08_Exercise83And810Drift_v3
import Theorems.hex_aa.hex_1b.Thm_Kyprianou_Ch08_StageB_part_exercise8_3_i_v3
import Theorems.hex_1c.hex_2c.Thm_Kyprianou_Ch08_StageB_part_exercise8_3_ii_v3
import Theorems.hex_fa.hex_fc.Thm_Kyprianou_Ch08_StageB_part_exercise8_3_iii_v3
set_option autoImplicit false
open Kyprianou.Ch08.StageB

theorem solution : sourceCertificate_exercise8_3_v3 := by
  exact ⟨Kyprianou.Ch08.StageB.part_exercise8_3_i_v3,
    Kyprianou.Ch08.StageB.part_exercise8_3_ii_v3,
    Kyprianou.Ch08.StageB.part_exercise8_3_iii_v3⟩
