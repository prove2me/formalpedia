-- Prove2me | solution 1 for ProperDelayMajorization.sprPair_shift_invariant
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:16:41.622282+00:00
-- url     : https://prove2.me/submissions/bdebbe96-995d-45e2-87fd-2f5ed29b5899

import Definitions.hex_4d.hex_2c.Def_ProperDelayMajorization_9ZSVFM

open ProperDelayMajorization ProperDelayMajorization.GInt ProperDelayMajorization.Herm2 GInt Herm2

theorem solution (c : Int) (top bot : List Int) :
    sprPair (shiftList c top) (shiftList c bot) = sprPair top bot := by
  induction top generalizing bot with
  | nil => simp [shiftList, sprPair]
  | cons t ts ih =>
    cases bot with
    | nil => simp [shiftList, sprPair]
    | cons b bs =>
      simp only [shiftList, List.map_cons, sprPair]
      congr 1
      · omega
      · exact ih bs
