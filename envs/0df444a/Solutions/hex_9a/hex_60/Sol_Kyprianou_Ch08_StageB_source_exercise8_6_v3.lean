-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.source_exercise8_6_v3
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:23:19.837612+00:00
-- url     : https://prove2.me/submissions/20cc87ec-66cc-4a6d-8583-0d477b2ea71f

import Definitions.hex_74.hex_95.Def_Kyprianou_Ch08_Exercise86_v3
import Theorems.hex_8b.hex_4e.Thm_Kyprianou_Ch08_StageB_part_exercise8_6_noGaussian_v3
import Theorems.hex_2e.hex_9c.Thm_Kyprianou_Ch08_StageB_part_exercise8_6_gaussian_v3

set_option autoImplicit false
open Kyprianou.Ch08.StageB

theorem solution : sourceCertificate_exercise8_6_v3 := by
  exact ⟨part_exercise8_6_noGaussian_v3, part_exercise8_6_gaussian_v3⟩
