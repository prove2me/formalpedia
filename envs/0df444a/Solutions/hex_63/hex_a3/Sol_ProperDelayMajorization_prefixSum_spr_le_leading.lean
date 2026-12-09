-- Prove2me | solution 1 for ProperDelayMajorization.prefixSum_spr_le_leading
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T15:17:04.315154+00:00
-- url     : https://prove2.me/submissions/8e45bd43-a331-4b9e-9313-8b599b2236ab

import Definitions.hex_4d.hex_2c.Def_ProperDelayMajorization_9ZSVFM

open ProperDelayMajorization ProperDelayMajorization.GInt ProperDelayMajorization.Herm2 GInt Herm2

theorem solution (r : Nat) (top bot : List Int)
    (hlen : top.length = bot.length) (hbot : AllNonneg bot) :
    prefixSum r (sprPair top bot) ≤ prefixSum r top := by
  induction r generalizing top bot with
  | zero => simp [prefixSum]
  | succ r ih =>
    cases top with
    | nil =>
      cases bot with
      | nil => simp [sprPair, prefixSum]
      | cons _ _ => simp at hlen
    | cons t ts =>
      cases bot with
      | nil => simp at hlen
      | cons b bs =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        simp only [sprPair, prefixSum]
        have hb : 0 ≤ b := hbot b (List.mem_cons_self ..)
        have htail := ih ts bs hlen (fun y hy => hbot y (List.mem_cons_of_mem b hy))
        omega
