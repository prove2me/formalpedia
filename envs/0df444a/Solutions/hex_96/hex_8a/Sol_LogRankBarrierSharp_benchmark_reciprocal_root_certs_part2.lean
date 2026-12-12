-- Prove2me | solution 1 for LogRankBarrierSharp.benchmark_reciprocal_root_certs_part2
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:58:38.462673+00:00
-- url     : https://prove2.me/submissions/22d2e530-6c90-4c5b-9ad4-91644624adaf

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat

theorem solution : RootCertsRecip2 := by
  unfold RootCertsRecip2
  decide +kernel
