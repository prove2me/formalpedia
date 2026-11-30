-- Prove2me | solution 1 for WeilDefect.RPB108.DNE27Even.retainedLower_pos
-- status  : ACCEPTED   (prove)
-- author  : @waitingintime
-- created : 2026-10-11T03:18:05.517409+00:00
-- url     : https://prove2.me/submissions/43e70574-1041-48f7-981f-f72e204055ab

import Definitions.hex_c7.hex_99.Def_RPB108_DNE27MixedEnergy_Even
open scoped BigOperators
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
open WeilDefect.RPB108 WeilDefect.RPB108.DNE27Even
theorem solution : 0 < retainedLower := by norm_num [retainedLower]
