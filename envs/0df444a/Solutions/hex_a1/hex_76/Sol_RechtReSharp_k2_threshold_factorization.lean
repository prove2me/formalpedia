-- Prove2me | solution 1 for RechtReSharp.k2_threshold_factorization
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:38:51.328378+00:00
-- url     : https://prove2.me/submissions/971d862c-6d87-4329-8c83-7151bc495206

import Definitions.hex_fe.hex_0a.Def_RechtReSharpThreshold_9MWAVD

open RechtReSharp

theorem solution (n p q : Int) :
    n * n * (q * q - p * p) - 4 * n * q * q + 4 * q * q =
      (n * (q - p) - 2 * q) * (n * (q + p) - 2 * q) := by
  grind
