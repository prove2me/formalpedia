-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.chapterEightMain_v4
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-24T13:06:40.680936+00:00
-- url     : https://prove2.me/submissions/fcf775da-203d-44c8-a79c-589bf24975f1
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_90.hex_62.Def_Kyprianou_Ch08_Corrected89_Cumulative_v4
import Theorems.hex_dd.hex_90.Thm_Kyprianou_Ch08_StageB_source_result8_1_v2
import Theorems.hex_4c.hex_c4.Thm_Kyprianou_Ch08_StageB_source_result8_2_v2
import Theorems.hex_9d.hex_54.Thm_Kyprianou_Ch08_StageB_source_result8_3_v2
import Theorems.hex_d8.hex_ee.Thm_Kyprianou_Ch08_StageB_source_result8_4_v2
import Theorems.hex_f8.hex_8a.Thm_Kyprianou_Ch08_StageB_source_result8_5_v2
import Theorems.hex_99.hex_67.Thm_Kyprianou_Ch08_StageB_source_result8_6_v3
import Theorems.hex_5c.hex_34.Thm_Kyprianou_Ch08_StageB_source_result8_7_v2
import Theorems.hex_63.hex_fe.Thm_Kyprianou_Ch08_StageB_source_result8_8_v2
import Theorems.hex_18.hex_74.Thm_Kyprianou_Ch08_StageB_source_result8_9_v3
import Theorems.hex_7d.hex_e3.Thm_Kyprianou_Ch08_StageB_source_result8_10_v2
import Theorems.hex_1f.hex_ad.Thm_Kyprianou_Ch08_StageB_source_result8_11_v2
import Theorems.hex_e4.hex_40.Thm_Kyprianou_Ch08_StageB_source_result8_12_v2
import Theorems.hex_dd.hex_0f.Thm_Kyprianou_Ch08_StageB_source_exercise8_1_v2
import Theorems.hex_44.hex_f0.Thm_Kyprianou_Ch08_StageB_source_exercise8_2_v2
import Theorems.hex_9e.hex_5c.Thm_Kyprianou_Ch08_StageB_source_exercise8_3_v2
import Theorems.hex_f8.hex_0d.Thm_Kyprianou_Ch08_StageB_source_exercise8_4_v2
import Theorems.hex_b8.hex_44.Thm_Kyprianou_Ch08_StageB_source_exercise8_5_v2
import Theorems.hex_33.hex_68.Thm_Kyprianou_Ch08_StageB_source_exercise8_6_v2
import Theorems.hex_d0.hex_2f.Thm_Kyprianou_Ch08_StageB_source_exercise8_7_v2
import Theorems.hex_29.hex_c9.Thm_Kyprianou_Ch08_StageB_source_exercise8_8_v2
import Theorems.hex_0d.hex_b1.Thm_Kyprianou_Ch08_StageB_source_exercise8_9_v2
import Theorems.hex_27.hex_92.Thm_Kyprianou_Ch08_StageB_source_exercise8_10_v2
import Theorems.hex_91.hex_e5.Thm_Kyprianou_Ch08_StageB_source_exercise8_11_v2
import Theorems.hex_75.hex_dc.Thm_Kyprianou_Ch08_StageB_source_exercise8_12_v2

set_option autoImplicit false
open Kyprianou.Ch08.StageB

theorem solution : sourceCertificate_chapterEightMain_v4 := by
  exact ⟨source_result8_1_v2,
    source_result8_2_v2,
    source_result8_3_v2,
    source_result8_4_v2,
    source_result8_5_v2,
    source_result8_6_v3,
    source_result8_7_v2,
    source_result8_8_v2,
    source_result8_9_v3,
    source_result8_10_v2,
    source_result8_11_v2,
    source_result8_12_v2,
    source_exercise8_1_v2,
    source_exercise8_2_v2,
    source_exercise8_3_v2,
    source_exercise8_4_v2,
    source_exercise8_5_v2,
    source_exercise8_6_v2,
    source_exercise8_7_v2,
    source_exercise8_8_v2,
    source_exercise8_9_v2,
    source_exercise8_10_v2,
    source_exercise8_11_v2,
    source_exercise8_12_v2⟩
