-- Prove2me | solution 2 for YmActionUniversality.odd_cubes_and_symanzik_ratio
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:51:45.668535+00:00
-- url     : https://prove2.me/submissions/17cc53fd-10e5-4454-a91f-9f851aa58968

import Definitions.hex_4d.hex_a2.Def_ActionUniversalityCerts_9JHSCH

open YmActionUniversality

theorem solution : (List.range 12).all (fun N => decide (sumOddCubes N + N * N = 2 * N * N * N * N)) = true ∧ 270 * 2 = 36 * 15 := by
  refine ⟨?_, ?_⟩ <;> decide +kernel
