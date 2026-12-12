-- Prove2me | solution 2 for LogRankBarrierSharp.benchmark_spectrum_root_certs
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:02:02.303599+00:00
-- url     : https://prove2.me/submissions/e909244f-8f95-4288-a547-5f95610e9d8a

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat

theorem solution : RootCertsSpectrum := by
  unfold RootCertsSpectrum; decide
