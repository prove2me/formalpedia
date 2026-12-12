-- Prove2me | solution 1 for Airr_9S1RQJ.SchurGramHouseholderPEnergy.dotFin_add_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:59:00.352043+00:00
-- url     : https://prove2.me/submissions/4c11577e-bf0d-48c7-ab75-6463f9a5c5b3

import Definitions.hex_8b.hex_0a.Def_SchurGramHouseholderPEnergy_9S1RQJ

open Airr_9S1RQJ.SchurGramHouseholderPEnergy Airr_9S1RQJ SchurGramHouseholderPEnergy

theorem solution : {d : Nat} → (a b c : Fin d → Int) →
    dotFin (fun i => a i + b i) c = dotFin a c + dotFin b c
  | 0, _, _, _ => rfl
  | d + 1, a, b, c => by
    simp only [dotFin]
    rw [solution (fun i => a i.succ) (fun i => b i.succ) (fun i => c i.succ), Int.add_mul]
    omega
