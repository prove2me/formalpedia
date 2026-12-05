-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.part_exercise8_4_ii_v2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:14:13.872476+00:00
-- url     : https://prove2.me/submissions/03f7cce0-46e1-417c-b790-c9545f18418f

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Theorems.hex_e4.hex_84.Thm_Kyprianou_Ch08_StageB_sourceBVScaleSmoothnessCriteriaV1
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
set_option autoImplicit false

theorem solution : exercise8_4_ii := by
  intro Ω _ P _ D ψ W hψ hW hBV _
  exact (sourceBVScaleSmoothnessCriteriaV1 Ω P D ψ (W 0) hψ hBV 0 le_rfl (hW 0 le_rfl)).2
