-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.part_exercise8_4_i_v2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:08:41.748361+00:00
-- url     : https://prove2.me/submissions/7f8f85d7-ba3a-40e3-8e49-8b6b94987ca5

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Theorems.hex_10.hex_7e.Thm_Kyprianou_Ch08_StageB_sourceExercise84ForwardV1
import Theorems.hex_ab.hex_b0.Thm_Kyprianou_Ch08_StageB_sourceExercise84ReverseV1

open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution : exercise8_4_i := by
  intro Ω _ P _ D ψ W hψ hW hBV hup
  exact ⟨sourceExercise84ReverseV1 Ω P D ψ W hψ hW hBV hup,
    sourceExercise84ForwardV1 Ω P D ψ W hψ hW hBV hup⟩
