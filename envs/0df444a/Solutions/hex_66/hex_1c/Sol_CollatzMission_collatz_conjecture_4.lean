-- Prove2me | solution 4 for CollatzMission.collatz_conjecture
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-08T19:40:43.179429+00:00
-- url     : https://prove2.me/submissions/b1b1d055-a1b7-4f91-aa5f-27bd59496320
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_d2.hex_89.Thm_collatz_reaches_one_or_twenty_nine_residues_mod6561
import Theorems.hex_41.hex_d2.Thm_collatz_reaches_one_on_twenty_nine_residues_mod6561

theorem solution (n : ℕ) (hn : 0 < n) :
    ∃ m : ℕ, collatzStep^[m] n = 1 := by
  obtain ⟨t, ht | hclass⟩ := collatz_reaches_one_or_twenty_nine_residues_mod6561 n hn
  · exact ⟨t, ht⟩
  · obtain ⟨s, hs⟩ := collatz_reaches_one_on_twenty_nine_residues_mod6561 (collatzStep^[t] n) hclass
    exact ⟨s+t, (Function.iterate_add_apply _ _ _ _).trans hs⟩
