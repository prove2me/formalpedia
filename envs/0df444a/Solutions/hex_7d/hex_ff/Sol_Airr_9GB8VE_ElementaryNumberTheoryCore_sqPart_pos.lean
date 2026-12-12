-- Prove2me | solution 1 for Airr_9GB8VE.ElementaryNumberTheoryCore.sqPart_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T06:01:47.560095+00:00
-- url     : https://prove2.me/submissions/01cd50f1-afe2-4369-a946-c0d2ff86a4c3

import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Prime.Basic
import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ
theorem solution (n : Nat) (hn : 1 ≤ n) : 1 ≤ sqPart n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, hn with
    | 1, _ => simp [sqPart]
    | n+2, _ =>
      rw [sqPart]
      by_cases h : 2 ≤ minPrimeFactor (n+2) ∧ minPrimeFactor (n+2) ∣ (n+2)
      · rw [dif_pos h]
        dsimp only
        have hp : 2 ≤ minPrimeFactor (n+2) := h.1
        have hq : 1 ≤ (n+2) / minPrimeFactor (n+2) := Nat.div_pos (Nat.le_of_dvd (by omega) h.2) (by omega)
        have hqlt : (n+2) / minPrimeFactor (n+2) < n+2 := Nat.div_lt_self (by omega) hp
        by_cases h2 : minPrimeFactor (n+2) ∣ (n+2) / minPrimeFactor (n+2)
        · rw [if_pos h2]
          have hq' : 1 ≤ ((n+2) / minPrimeFactor (n+2)) / minPrimeFactor (n+2) :=
            Nat.div_pos (Nat.le_of_dvd (by omega) h2) (by omega)
          have := ih (((n+2) / minPrimeFactor (n+2)) / minPrimeFactor (n+2)) (lt_of_le_of_lt (Nat.div_le_self _ _) hqlt) hq'
          nlinarith
        · rw [if_neg h2]
          exact ih _ hqlt hq
      · rw [dif_neg h]
