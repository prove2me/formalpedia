-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.part_exercise8_4_iii_v2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:14:17.223162+00:00
-- url     : https://prove2.me/submissions/fceee7ed-1d81-4672-b0db-2b9d9bfaf6a5

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Theorems.hex_e4.hex_84.Thm_Kyprianou_Ch08_StageB_sourceBVScaleSmoothnessCriteriaV1
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
set_option autoImplicit false

theorem solution : exercise8_4_iii := by
  intro Ω _ P _ D ψ W hψ hW hBV q h
  have hq : 0 ≤ q := h.elim le_of_lt (fun e => e.1.ge)
  exact sourceBVScaleSmoothnessCriteriaV1 Ω P D ψ (W q) hψ hBV q hq (hW q hq)
