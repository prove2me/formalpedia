-- Prove2me | solution 1 for Replay191.blank_to_pc22
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-13T19:34:45.615473+00:00
-- url     : https://prove2.me/submissions/34fae13a-b063-426c-9c98-b8d3ed19beca

import Definitions.hex_df.hex_65.Def_BBBBlankFrame
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000
theorem solution : Replay191.runBlankSteps 15940 ⟨0,0,0,0⟩ =
      Replay191.sourceFrame (-22) 0x3f3fffffffff 28 8081 [2,0,0,0,0,0,0,0,0] :=
  Replay191.through15940.trans (by decide)
