-- Prove2me | solution 2 for SphericalTomaszewskiAll24.sum_list_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:47:19.623758+00:00
-- url     : https://prove2.me/submissions/6c693b2d-0165-4aae-b64a-d0213e49806b

import Definitions.hex_cc.hex_d6.Def_SphericalTomaszewskiAll24_8BN9RJ

open SphericalTomaszewskiAll24

theorem solution : ∀ (xs : List Int), (∀ x ∈ xs, 0 ≤ x) → 0 ≤ xs.sum
  | [], _ => Int.le_refl 0
  | x :: xs, h => by
    have hx : 0 ≤ x := h x (List.Mem.head xs)
    have hxs : 0 ≤ xs.sum := solution xs (fun y hy => h y (List.Mem.tail x hy))
    exact Int.add_nonneg hx hxs
