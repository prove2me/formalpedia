-- Prove2me | solution 3 for Kyprianou.Ch08.StageB.source_exercise8_2_v2
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-03T09:14:49.580156+00:00
-- url     : https://prove2.me/submissions/ca1e2f26-f9bb-4313-ab8f-9a49448bc67d

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_c0.hex_db.Thm_Kyprianou_Ch08_StageB_part_exercise8_2_i_v2
import Theorems.hex_69.hex_56.Thm_Kyprianou_Ch08_StageB_part_exercise8_2_ii_v2
import Theorems.hex_af.hex_8d.Thm_Kyprianou_Ch08_StageB_part_exercise8_2_iii_v2
import Theorems.hex_cd.hex_99.Thm_Kyprianou_Ch08_StageB_part_exercise8_2_iv_v2
set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Topology
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem solution : Kyprianou.Ch08.StageB.sourceCertificate_exercise8_2 :=
  ⟨Kyprianou.Ch08.StageB.part_exercise8_2_i_v2,
   Kyprianou.Ch08.StageB.part_exercise8_2_ii_v2,
   Kyprianou.Ch08.StageB.part_exercise8_2_iii_v2,
   Kyprianou.Ch08.StageB.part_exercise8_2_iv_v2⟩
