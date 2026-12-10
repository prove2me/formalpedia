-- Prove2me | solution 1 for AirrF40EseCriticalDimension.n5_sample_points_strictly_interior
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:47:31.616832+00:00
-- url     : https://prove2.me/submissions/a6505030-bd83-462c-9c62-057137174f74

import Definitions.hex_e0.hex_cf.Def_EseCriticalDimensionCore_82B8AG

open AirrF40EseCriticalDimension

theorem solution (mu1 r : Nat)
    (hodd : mu1 % 2 = 1) (h3 : mu1 ≥ 3) (hr1 : r ≥ 1) (hrmax : 2 * r ≤ mu1 - 1) :
    0 < 2 * r - 1 ∧ 2 * r - 1 < mu1 := by
  refine ⟨by omega, by omega⟩
