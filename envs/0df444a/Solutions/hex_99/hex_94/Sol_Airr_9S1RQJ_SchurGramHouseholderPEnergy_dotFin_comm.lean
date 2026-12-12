-- Prove2me | solution 1 for Airr_9S1RQJ.SchurGramHouseholderPEnergy.dotFin_comm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:59:33.932659+00:00
-- url     : https://prove2.me/submissions/2cddfe69-9089-4654-91f3-7c0367e561f9

import Definitions.hex_8b.hex_0a.Def_SchurGramHouseholderPEnergy_9S1RQJ

open Airr_9S1RQJ.SchurGramHouseholderPEnergy Airr_9S1RQJ SchurGramHouseholderPEnergy

theorem solution : {d : Nat} → (a b : Fin d → Int) → dotFin a b = dotFin b a
  | 0, _, _ => rfl
  | d + 1, a, b => by
    simp only [dotFin]
    rw [solution (fun i => a i.succ) (fun i => b i.succ), Int.mul_comm]
