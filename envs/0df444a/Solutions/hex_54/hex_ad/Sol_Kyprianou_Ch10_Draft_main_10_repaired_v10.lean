-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.main_10_repaired_v10
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-09T16:43:33.506607+00:00
-- url     : https://prove2.me/submissions/fec0d32f-e709-4b1a-ba70-bae47898af59

import Definitions.hex_d9.hex_98.Def_Kyprianou_Ch10_Round32
import Theorems.hex_6b.hex_15.Thm_Kyprianou_Ch10_Draft_result_10_1
import Theorems.hex_3f.hex_5f.Thm_Kyprianou_Ch10_Round21_result_10_2_v2
import Theorems.hex_6d.hex_bb.Thm_Kyprianou_Ch10_Draft_result_10_3
import Theorems.hex_80.hex_2e.Thm_Kyprianou_Ch10_Draft_result_10_5
import Theorems.hex_1c.hex_d2.Thm_Kyprianou_Ch10_result_10_6_v2
import Theorems.hex_7b.hex_32.Thm_Kyprianou_Ch10_result_10_7_v3
import Theorems.hex_dc.hex_43.Thm_Kyprianou_Ch10_Draft_result_10_8_v3
import Theorems.hex_fc.hex_f3.Thm_Kyprianou_Ch10_Draft_result_10_8_refuted
import Theorems.hex_e9.hex_a3.Thm_Kyprianou_Ch10_result_10_9_v2
import Theorems.hex_58.hex_27.Thm_Kyprianou_Ch10_Draft_result_10_9_refuted
import Theorems.hex_34.hex_f6.Thm_Kyprianou_Ch10_result_10_10_v2
import Theorems.hex_5b.hex_aa.Thm_Kyprianou_Ch10_result_10_11_v2
import Theorems.hex_94.hex_01.Thm_Kyprianou_Ch10_result_10_12_v3
import Theorems.hex_05.hex_ee.Thm_Kyprianou_Ch10_Round21_result_10_13_v3
import Theorems.hex_07.hex_22.Thm_Kyprianou_Ch10_Draft_result_10_14_v4
import Theorems.hex_b2.hex_cf.Thm_Kyprianou_Ch10_Draft_exercise_10_1
import Theorems.hex_1e.hex_1b.Thm_Kyprianou_Ch10_Draft_exercise_10_2_repaired_v2
import Theorems.hex_03.hex_4d.Thm_Kyprianou_Ch10_Round30_exercise_10_3_guarded

set_option autoImplicit false
open Filter Set ProbabilityTheory MeasureTheory
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

/-- Tenth revision of the repaired Chapter 10 main theorem: the honest census.

Every slot is discharged by a card that is already Proved; the three changed
slots are the conjunction of the repaired statement with the refutation of
the faithful statement (Corollaries 10.8 and 10.9) and the guarded twin of
Lemma 10.14.  No new mathematics. -/
theorem solution : Kyprianou.Ch10.Round32.chapterTenMainResultsRepairedV10 := by
  refine ⟨
    Kyprianou.Ch10.Draft.result_10_1,
    Kyprianou.Ch10.Round21.result_10_2_v2,
    Kyprianou.Ch10.Draft.result_10_3,
    Kyprianou.Ch10.Draft.result_10_5,
    Kyprianou.Ch10.result_10_6_v2,
    Kyprianou.Ch10.result_10_7_v3,
    ⟨Kyprianou.Ch10.Draft.result_10_8_v3, Kyprianou.Ch10.Draft.result_10_8_refuted⟩,
    ⟨Kyprianou.Ch10.result_10_9_v2, Kyprianou.Ch10.Draft.result_10_9_refuted⟩,
    Kyprianou.Ch10.result_10_10_v2,
    Kyprianou.Ch10.result_10_11_v2,
    Kyprianou.Ch10.result_10_12_v3,
    Kyprianou.Ch10.Round21.result_10_13_v3,
    Kyprianou.Ch10.Draft.result_10_14_v4,
    Kyprianou.Ch10.Draft.exercise_10_1,
    Kyprianou.Ch10.Draft.exercise_10_2_repaired_v2,
    Kyprianou.Ch10.Round30.exercise_10_3_guarded⟩
