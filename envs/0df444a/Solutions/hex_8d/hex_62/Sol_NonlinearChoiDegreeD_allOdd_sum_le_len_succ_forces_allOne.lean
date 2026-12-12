-- Prove2me | solution 1 for NonlinearChoiDegreeD.allOdd_sum_le_len_succ_forces_allOne
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:14:57.176826+00:00
-- url     : https://prove2.me/submissions/92185735-99b6-4b5f-a98b-9d9e18d4f90a

import Definitions.hex_64.hex_cb.Def_NonlinearChoiDegreeD_88JV9H
import Theorems.hex_b4.hex_de.Thm_NonlinearChoiDegreeD_allOdd_sum_ge_len

open NonlinearChoiDegreeD

theorem solution (xs : List Nat)
    (hodd : allOdd xs) (hsum : sumNat xs ≤ xs.length + 1) : allOne xs := by
  induction xs with
  | nil => trivial
  | cons x tl ih =>
    rcases hodd with ⟨hx, htl⟩
    have htl_ge := allOdd_sum_ge_len tl htl
    simp only [sumNat, List.length_cons] at hsum
    have hx1 : x = 1 := by omega
    refine ⟨hx1, ih htl ?_⟩
    omega
