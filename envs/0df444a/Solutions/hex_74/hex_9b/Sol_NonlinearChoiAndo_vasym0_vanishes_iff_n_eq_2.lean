-- Prove2me | solution 1 for NonlinearChoiAndo.vasym0_vanishes_iff_n_eq_2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T18:19:08.293741+00:00
-- url     : https://prove2.me/submissions/9207896e-3936-43f7-84e7-8d9ff176f271

import Definitions.hex_cb.hex_03.Def_NonlinearChoiAndo

open NonlinearChoiAndo in
theorem solution (n : Nat) (hn : 2 ≤ n) :
    n * (n - 2) * (n + 1) = 0 ↔ n = 2 := by
  constructor
  · intro h
    by_cases h2 : n = 2
    · exact h2
    · have hgt : 0 < n - 2 := by omega
      have hn0 : 0 < n := by omega
      have hnp : 0 < n + 1 := by omega
      have hpos : 0 < n * (n - 2) * (n + 1) :=
        Nat.mul_pos (Nat.mul_pos hn0 hgt) hnp
      omega
  · intro h; subst h; decide
