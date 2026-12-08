-- Prove2me | solution 1 for F128ChebyshevPrismCoronaCore.path_prism_L_k1_r2_check
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:24:31.312455+00:00
-- url     : https://prove2.me/submissions/bf346afd-1e19-4caf-9b17-15fb9c552b70

import Definitions.hex_b9.hex_f2.Def_ChebyshevPrismCoronaSNFCore_911900

open F128ChebyshevPrismCoronaCore

theorem solution :
    chebS (0 + 2) (2 - 1) = 2 := by decide
