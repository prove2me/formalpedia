-- Prove2me | solution 1 for YmActionUniversality.odd_cubes_and_symanzik_ratio
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:51:37.263791+00:00
-- url     : https://prove2.me/submissions/01b1bc22-9280-4db5-b0c9-9d499de69e69

import Definitions.hex_4d.hex_a2.Def_ActionUniversalityCerts_9JHSCH

open YmActionUniversality

theorem solution :
    (List.range 12).all (fun N =>
      decide (sumOddCubes N + N * N = 2 * N * N * N * N)) = true ∧
    270 * 2 = 36 * 15 := by
  decide
