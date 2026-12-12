-- Prove2me | solution 2 for LogRankBarrierSharp.benchmark_root_and_bound_zero_axiom_certs
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T20:02:19.182886+00:00
-- url     : https://prove2.me/submissions/d410e6bb-c1bb-47ff-a184-d58a42b26fdd

import Definitions.hex_b0.hex_72.Def_LogRankBarrierSharp_8E0S7E
import Theorems.hex_c2.hex_ce.Thm_LogRankBarrierSharp_benchmark_reciprocal_root_certs_part1
import Theorems.hex_96.hex_8a.Thm_LogRankBarrierSharp_benchmark_reciprocal_root_certs_part2
import Theorems.hex_62.hex_dd.Thm_LogRankBarrierSharp_benchmark_spectrum_root_certs

open LogRankBarrierSharp LogRankBarrierSharp.PosRat LogRankBarrierSharp.Mat2Int LogRankBarrierSharp.Mat3Int LogRankBarrierSharp.Z23 PosRat

theorem solution :
    RootCertsRecip1 ∧ RootCertsRecip2 ∧ RootCertsSpectrum :=
  ⟨benchmark_reciprocal_root_certs_part1, benchmark_reciprocal_root_certs_part2, benchmark_spectrum_root_certs⟩
