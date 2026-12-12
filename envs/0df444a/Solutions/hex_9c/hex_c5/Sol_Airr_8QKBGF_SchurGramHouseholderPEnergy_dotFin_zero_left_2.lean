-- Prove2me | solution 2 for Airr_8QKBGF.SchurGramHouseholderPEnergy.dotFin_zero_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:56:58.361793+00:00
-- url     : https://prove2.me/submissions/059662ab-ed4c-4f86-9a4a-7b1862001daa

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem solution : {d : Nat} → (b : Fin d → Int) →
    dotFin (fun _ => 0) b = 0
  | 0, _ => rfl
  | d + 1, b => by
    simp only [dotFin, Int.zero_mul, Int.zero_add]
    exact solution (fun i => b i.succ)
