-- Prove2me | solution 1 for LogRankBarrierSharp.benchmark_root_and_bound_zero_axiom_certs
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T19:55:46.060907+00:00
-- url     : https://prove2.me/submissions/7036942f-318f-41a6-9984-81893418213b

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat

theorem solution :
    RootCertsRecip1 ∧ RootCertsRecip2 ∧ RootCertsSpectrum := by
  unfold RootCertsRecip1 RootCertsRecip2 RootCertsSpectrum
  decide +kernel
