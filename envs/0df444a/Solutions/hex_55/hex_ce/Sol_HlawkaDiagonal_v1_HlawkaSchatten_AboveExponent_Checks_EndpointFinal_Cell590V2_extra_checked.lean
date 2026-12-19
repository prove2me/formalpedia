-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell590V2.extra_checked
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T07:01:28.113672+00:00
-- url     : https://prove2.me/submissions/4d939bb0-85f8-4e16-b0cb-519162ec55eb

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_9f.hex_bb.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ArithmeticGraph
import Definitions.hex_0c.hex_2a.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_EndpointFinal_EndpointCell590V2FinalV2
import Definitions.hex_67.hex_c4.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_ExtraGraphGuardsV2
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates

open HlawkaDiagonal_v1
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.Cell590V2
open HlawkaDiagonal_v1.HlawkaSchatten.BelowExponent.Vertex
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks
open RationalInterval VaryingPowerTrace ArithmeticGraph ArithmeticGraph.Indexed

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem solution : extraGuards.all (HlawkaSchatten.AboveExponent.Checks.ExtraGraphGuards.check (nodes.map Node.bounds)) = true := by
  decide +kernel
