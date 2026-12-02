-- Prove2me | solution 2 for Kyprianou.Ch09.stageC_completeChapterNine
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-02T11:36:40.678457+00:00
-- url     : https://prove2.me/submissions/b04fda60-b171-47bf-8939-40b5c30524ac
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_a4.hex_ad.Def_Kyprianou_Ch09_SourceCertificates
import Theorems.hex_c2.hex_c3.Thm_Kyprianou_Ch09_stageC_result_9_1
import Theorems.hex_6f.hex_4a.Thm_Kyprianou_Ch09_stageC_result_9_2
import Theorems.hex_95.hex_4a.Thm_Kyprianou_Ch09_stageC_result_9_3
import Theorems.hex_b8.hex_00.Thm_Kyprianou_Ch09_stageC_result_9_4
import Theorems.hex_54.hex_73.Thm_Kyprianou_Ch09_stageC_result_9_6
import Theorems.hex_2e.hex_31.Thm_Kyprianou_Ch09_stageC_result_9_7
import Theorems.hex_2d.hex_8e.Thm_Kyprianou_Ch09_stageC_result_9_8
import Theorems.hex_d2.hex_5e.Thm_Kyprianou_Ch09_stageC_result_9_9
import Theorems.hex_b5.hex_b3.Thm_Kyprianou_Ch09_stageC_result_9_10
import Theorems.hex_b4.hex_08.Thm_Kyprianou_Ch09_stageC_result_9_11
import Theorems.hex_5c.hex_9f.Thm_Kyprianou_Ch09_stageC_result_9_12
import Theorems.hex_97.hex_b4.Thm_Kyprianou_Ch09_stageC_result_9_13
import Theorems.hex_1d.hex_7b.Thm_Kyprianou_Ch09_stageC_result_9_14
import Theorems.hex_12.hex_d7.Thm_Kyprianou_Ch09_stageC_result_9_15
import Theorems.hex_c9.hex_35.Thm_Kyprianou_Ch09_stageC_exercise_9_1
import Theorems.hex_f0.hex_9a.Thm_Kyprianou_Ch09_stageC_exercise_9_2
set_option autoImplicit false

open Kyprianou.Ch09
universe v

theorem solution :
  certificate_result_9_1 ∧
    certificate_result_9_2 ∧
    certificate_result_9_3 ∧
    certificate_result_9_4 ∧
    certificate_result_9_6 ∧
    certificate_result_9_7 ∧
    certificate_result_9_8.{v} ∧
    certificate_result_9_9 ∧
    certificate_result_9_10 ∧
    certificate_result_9_11 ∧
    certificate_result_9_12 ∧
    certificate_result_9_13 ∧
    certificate_result_9_14 ∧
    certificate_result_9_15 ∧
    certificate_exercise_9_1 ∧
    certificate_exercise_9_2 := by
  exact ⟨
    Kyprianou.Ch09.stageC_result_9_1,
    Kyprianou.Ch09.stageC_result_9_2,
    Kyprianou.Ch09.stageC_result_9_3,
    Kyprianou.Ch09.stageC_result_9_4,
    Kyprianou.Ch09.stageC_result_9_6,
    Kyprianou.Ch09.stageC_result_9_7,
    Kyprianou.Ch09.stageC_result_9_8,
    Kyprianou.Ch09.stageC_result_9_9,
    Kyprianou.Ch09.stageC_result_9_10,
    Kyprianou.Ch09.stageC_result_9_11,
    Kyprianou.Ch09.stageC_result_9_12,
    Kyprianou.Ch09.stageC_result_9_13,
    Kyprianou.Ch09.stageC_result_9_14,
    Kyprianou.Ch09.stageC_result_9_15,
    Kyprianou.Ch09.stageC_exercise_9_1,
    Kyprianou.Ch09.stageC_exercise_9_2
  ⟩
