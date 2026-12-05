-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_exercise8_10_v3
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:24:37.609778+00:00
-- url     : https://prove2.me/submissions/5eefd97a-e339-4104-a582-7d4dae1d2c17

import Definitions.hex_b6.hex_d9.Def_Kyprianou_Ch08_Exercise83And810Drift_v3
import Theorems.hex_e7.hex_7b.Thm_Kyprianou_Ch08_StageB_part_exercise8_10_i_v2
import Theorems.hex_98.hex_e6.Thm_Kyprianou_Ch08_StageB_part_exercise8_10_ii_v3
import Theorems.hex_18.hex_c6.Thm_Kyprianou_Ch08_StageB_part_exercise8_10_iii_v2
import Theorems.hex_fa.hex_38.Thm_Kyprianou_Ch08_StageB_part_exercise8_10_iv_v2
set_option autoImplicit false
open Kyprianou.Ch08.StageB

theorem solution : sourceCertificate_exercise8_10_v3 := by
  exact ⟨Kyprianou.Ch08.StageB.part_exercise8_10_i_v2,
    Kyprianou.Ch08.StageB.part_exercise8_10_ii_v3,
    Kyprianou.Ch08.StageB.part_exercise8_10_iii_v2,
    Kyprianou.Ch08.StageB.part_exercise8_10_iv_v2⟩
