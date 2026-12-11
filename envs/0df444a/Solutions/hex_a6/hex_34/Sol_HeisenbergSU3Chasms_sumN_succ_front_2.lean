-- Prove2me | solution 2 for HeisenbergSU3Chasms.sumN_succ_front
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T09:03:39.271986+00:00
-- url     : https://prove2.me/submissions/ccf85ae7-bcbc-423b-8ab9-f24caf4e35de

import Definitions.hex_5c.hex_b4.Def_HeisenbergSU3Chasms_96MVZ6

open HeisenbergSU3Chasms

theorem solution (k : Nat) (f : Nat → Rat) :
    sumN (k + 1) f = f 0 + sumN k (fun i => f (i + 1)) := by
  induction k with
  | zero => simp only [sumN]; grind
  | succ m ih =>
    have h1 : sumN (m + 2) f = sumN (m + 1) f + f (m + 1) := rfl
    have h2 : sumN (m + 1) (fun i => f (i + 1)) = sumN m (fun i => f (i + 1)) + f (m + 1) := rfl
    rw [h1, h2, ih]
    grind
