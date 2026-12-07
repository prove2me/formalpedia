-- Prove2me | solution 1 for Kyprianou.Ch10.Draft.main_10_repaired_v6
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-07T13:35:35.807383+00:00
-- url     : https://prove2.me/submissions/deb54e50-0ca8-4910-a3b9-0fbc08d5f74f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_30.hex_66.Def_Kyprianou_Ch10_Round15Align
import Definitions.hex_77.hex_f6.Def_Kyprianou_Ch10_Round18Align
import Definitions.hex_f8.hex_8e.Def_Kyprianou_Ch10_Round19
import Theorems.hex_a6.hex_64.Thm_Kyprianou_Ch10_Round6_child_certtheorem10_1_conservative
import Theorems.hex_b5.hex_ce.Thm_Kyprianou_Ch10_Draft_result_10_2
import Theorems.hex_6d.hex_bb.Thm_Kyprianou_Ch10_Draft_result_10_3
import Theorems.hex_80.hex_2e.Thm_Kyprianou_Ch10_Draft_result_10_5
import Theorems.hex_1c.hex_d2.Thm_Kyprianou_Ch10_result_10_6_v2
import Theorems.hex_7b.hex_32.Thm_Kyprianou_Ch10_result_10_7_v3
import Theorems.hex_dc.hex_43.Thm_Kyprianou_Ch10_Draft_result_10_8_v3
import Theorems.hex_e9.hex_a3.Thm_Kyprianou_Ch10_result_10_9_v2
import Theorems.hex_34.hex_f6.Thm_Kyprianou_Ch10_result_10_10_v2
import Theorems.hex_5b.hex_aa.Thm_Kyprianou_Ch10_result_10_11_v2
import Theorems.hex_72.hex_ba.Thm_Kyprianou_Ch10_Draft_result_10_12
import Theorems.hex_21.hex_22.Thm_Kyprianou_Ch10_Draft_result_10_13
import Theorems.hex_80.hex_76.Thm_Kyprianou_Ch10_Draft_result_10_14
import Theorems.hex_b2.hex_cf.Thm_Kyprianou_Ch10_Draft_exercise_10_1
import Theorems.hex_1e.hex_1b.Thm_Kyprianou_Ch10_Draft_exercise_10_2_repaired_v2
import Theorems.hex_9f.hex_ec.Thm_Kyprianou_Ch10_Draft_exercise_10_3

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.Round19

/-- The repaired Chapter 10 main theorem, sixth revision. The sixteen obligations are each
    imported as a platform theorem; the parent auto-resolves when every child is proved. The
    Corollary 10.8 obligation is the third revision, the published Proved content. -/
theorem solution : Kyprianou.Ch10.Round19.chapterTenMainResultsRepairedV6 := by
  refine ⟨
    Kyprianou.Ch10.Round6.child_certtheorem10_1_conservative,
    Kyprianou.Ch10.Draft.result_10_2,
    Kyprianou.Ch10.Draft.result_10_3,
    Kyprianou.Ch10.Draft.result_10_5,
    Kyprianou.Ch10.result_10_6_v2,
    Kyprianou.Ch10.result_10_7_v3,
    Kyprianou.Ch10.Draft.result_10_8_v3,
    Kyprianou.Ch10.result_10_9_v2,
    Kyprianou.Ch10.result_10_10_v2,
    Kyprianou.Ch10.result_10_11_v2,
    Kyprianou.Ch10.Draft.result_10_12,
    Kyprianou.Ch10.Draft.result_10_13,
    Kyprianou.Ch10.Draft.result_10_14,
    Kyprianou.Ch10.Draft.exercise_10_1,
    Kyprianou.Ch10.Draft.exercise_10_2_repaired_v2,
    Kyprianou.Ch10.Draft.exercise_10_3⟩
