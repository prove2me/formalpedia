-- Prove2me | solution 1 for SphericalTomaszewskiAll24.thm1_elemSym2_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:48:20.408228+00:00
-- url     : https://prove2.me/submissions/f54c6657-4872-460e-ad72-854ee15db0da

import Definitions.hex_cc.hex_d6.Def_SphericalTomaszewskiAll24_8BN9RJ
import Theorems.hex_44.hex_d8.Thm_SphericalTomaszewskiAll24_sum_list_nonneg

open SphericalTomaszewskiAll24

theorem solution : ∀ (xs : List Int), (∀ x ∈ xs, 0 ≤ x) → 0 ≤ elemSym2 xs
  | [], _ => Int.le_refl 0
  | x :: xs, h => by
    have hx : 0 ≤ x := h x (List.Mem.head xs)
    have hxs : 0 ≤ xs.sum := sum_list_nonneg xs (fun y hy => h y (List.Mem.tail x hy))
    exact Int.add_nonneg (Int.mul_nonneg hx hxs) (solution xs (fun y hy => h y (List.Mem.tail x hy)))
