-- Prove2me | solution 1 for KilledVonMisesBridge.finSum_swap
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T12:07:11.504099+00:00
-- url     : https://prove2.me/submissions/3191d894-3fad-423a-a77a-5b3051b5dffd

import Definitions.hex_b1.hex_2a.Def_KilledVonMisesBridge_9M3T9S
import Theorems.hex_c3.hex_a9.Thm_KilledVonMisesBridge_finSum_add
import Theorems.hex_db.hex_2d.Thm_KilledVonMisesBridge_finSum_zero

open KilledVonMisesBridge

theorem solution (M N : Nat) (f : Nat → Nat → Rat) :
    finSum M (fun i => finSum N (fun j => f i j)) =
    finSum N (fun j => finSum M (fun i => f i j)) := by
  induction M with
  | zero =>
    simp only [finSum]
    exact (finSum_zero N).symm
  | succ m ihm =>
    simp only [finSum]
    rw [ihm, ← finSum_add]
