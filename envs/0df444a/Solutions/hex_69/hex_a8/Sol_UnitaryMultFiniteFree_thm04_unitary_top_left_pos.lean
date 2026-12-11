-- Prove2me | solution 1 for UnitaryMultFiniteFree.thm04_unitary_top_left_pos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:14:46.117937+00:00
-- url     : https://prove2.me/submissions/1ee734a1-5772-4f5f-a954-4d0c678fc376

import Theorems.hex_62.hex_f6.Thm_UnitaryMultFiniteFree_int_mul_pos
import Theorems.hex_ce.hex_0f.Thm_UnitaryMultFiniteFree_thm03_unitary_top_left_identity

open UnitaryMultFiniteFree

theorem solution (n D2 A B : Int)
    (hn : 2 ≤ n) (hA : A < D2) (hB : B < D2) :
    0 < n * ((D2 * D2 - A * B) - B * (D2 - A) - A * (D2 - B)) := by
  rw [thm03_unitary_top_left_identity]
  have hn0 : 0 < n := by omega
  have ha : 0 < D2 - A := by omega
  have hb : 0 < D2 - B := by omega
  exact int_mul_pos hn0 (int_mul_pos ha hb)
