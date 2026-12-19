-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialFinal.Cell604.graph_checked
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T07:46:34.658148+00:00
-- url     : https://prove2.me/submissions/3fd8e705-7d8a-4842-9958-c2bae055cd80

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_67.hex_c4.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ExtraGraphGuardsV2
import Definitions.hex_86.hex_8e.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_LocalTrialFinal_LocalTrialCell604FinalV2
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates

open HlawkaDiagonal_v1
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.LocalTrialFinal.Cell604
open HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
open RationalInterval VaryingPowerTrace ArithmeticGraph ArithmeticGraph.Indexed

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem solution : graphCheck [] nodes [] = true := by
  decide +kernel
