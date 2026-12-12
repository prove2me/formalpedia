-- Prove2me | solution 2 for LogRankBarrierSharp.benchmark_reciprocal_root_certs_part2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:01:45.375417+00:00
-- url     : https://prove2.me/submissions/cf500c93-ca4c-4404-8483-4dba91385317

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat

theorem solution : RootCertsRecip2 := by
  unfold RootCertsRecip2; decide
