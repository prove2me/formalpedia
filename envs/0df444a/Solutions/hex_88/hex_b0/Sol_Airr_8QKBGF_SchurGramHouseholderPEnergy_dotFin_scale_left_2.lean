-- Prove2me | solution 2 for Airr_8QKBGF.SchurGramHouseholderPEnergy.dotFin_scale_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:56:47.228884+00:00
-- url     : https://prove2.me/submissions/60d65b1c-3318-4c66-9d4c-26cc9edd1655

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem solution : {d : Nat} → (s : Int) → (a b : Fin d → Int) →
    dotFin (fun i => s * a i) b = s * dotFin a b
  | 0, _, _, _ => by simp [dotFin]
  | d + 1, s, a, b => by
    simp only [dotFin]
    rw [solution s (fun i => a i.succ) (fun i => b i.succ), Int.mul_add, Int.mul_assoc]
