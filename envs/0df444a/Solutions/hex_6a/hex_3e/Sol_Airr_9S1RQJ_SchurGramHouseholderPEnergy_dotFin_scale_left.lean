-- Prove2me | solution 1 for Airr_9S1RQJ.SchurGramHouseholderPEnergy.dotFin_scale_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:59:50.601572+00:00
-- url     : https://prove2.me/submissions/d0fd174b-3440-4cda-8ddc-c241d0c75202

import Definitions.hex_8b.hex_0a.Def_SchurGramHouseholderPEnergy_9S1RQJ

open Airr_9S1RQJ.SchurGramHouseholderPEnergy Airr_9S1RQJ SchurGramHouseholderPEnergy

theorem solution : {d : Nat} → (s : Int) → (a b : Fin d → Int) →
    dotFin (fun i => s * a i) b = s * dotFin a b
  | 0, _, _, _ => by simp [dotFin]
  | d + 1, s, a, b => by
    simp only [dotFin]
    rw [solution s (fun i => a i.succ) (fun i => b i.succ), Int.mul_add, Int.mul_assoc]
