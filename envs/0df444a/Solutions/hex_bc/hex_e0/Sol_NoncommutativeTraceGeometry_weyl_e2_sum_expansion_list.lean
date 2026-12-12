-- Prove2me | solution 1 for NoncommutativeTraceGeometry.weyl_e2_sum_expansion_list
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T04:20:19.10122+00:00
-- url     : https://prove2.me/submissions/ac94dd04-9d3a-40a6-9b00-44240024c7b1

import Definitions.hex_c9.hex_1f.Def_NoncommutativeTraceGeometry_8QS8D2

open NoncommutativeTraceGeometry

theorem solution :
    ∀ (xs : List Int), (sumInt xs) ^ 2 = sumSqInt xs + 2 * elemSym2 xs
  | [] => by simp [sumInt, sumSqInt, elemSym2]
  | x :: xs => by
    simp only [sumInt, sumSqInt, elemSym2]
    have ih := solution xs
    grind
