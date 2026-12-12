-- Prove2me | solution 1 for LogRankBarrierSharp.benchmark_spectrum_root_certs
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:59:46.077827+00:00
-- url     : https://prove2.me/submissions/a5e45e4c-5b04-4dd2-b215-910c3c26c01d

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat

theorem solution : RootCertsSpectrum := by
  unfold RootCertsSpectrum
  decide +kernel
