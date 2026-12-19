-- Prove2me | solution 1 for HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal.all_endpoint_guards
-- status  : ACCEPTED   (prove)
-- author  : @savarin
-- created : 2026-12-15T07:18:18.690925+00:00
-- url     : https://prove2.me/submissions/5318d04b-f333-4047-8caa-9bd945289bf5

import Definitions.hex_23.hex_6d.Def_HlawkaDiagonal_v1_Bounds
import Definitions.hex_6a.hex_3d.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_EndpointFinal_EndpointGuards
import Definitions.hex_fd.hex_e1.Def_HlawkaDiagonal_v1_Data_AboveExponent_Checks_IndexedGraph
import Definitions.hex_01.hex_0a.Def_HlawkaDiagonal_v1_IntervalPredicates

open HlawkaDiagonal_v1
open HlawkaDiagonal_v1.HlawkaSchatten.AboveExponent.Checks.EndpointFinal

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem solution : guardRows.all endpointGuardCheck = true := by
  decide +kernel
