-- Prove2me | solution 1 for SphericalTomaszewskiAll24.thm1_elemSym3_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:48:37.226851+00:00
-- url     : https://prove2.me/submissions/aadd6a55-0831-4c5c-a9f0-91bde934d42a

import Definitions.hex_cc.hex_d6.Def_SphericalTomaszewskiAll24_8BN9RJ
import Theorems.hex_76.hex_be.Thm_SphericalTomaszewskiAll24_thm1_elemSym2_nonneg

open SphericalTomaszewskiAll24

theorem solution : ∀ (xs : List Int), (∀ x ∈ xs, 0 ≤ x) → 0 ≤ elemSym3 xs
  | [], _ => Int.le_refl 0
  | x :: xs, h => by
    have hx : 0 ≤ x := h x (List.Mem.head xs)
    have he2 : 0 ≤ elemSym2 xs := thm1_elemSym2_nonneg xs (fun y hy => h y (List.Mem.tail x hy))
    exact Int.add_nonneg (Int.mul_nonneg hx he2) (solution xs (fun y hy => h y (List.Mem.tail x hy)))
