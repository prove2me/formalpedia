-- Prove2me | solution 1 for Airr_8QKBGF.SchurGramHouseholderPEnergy.dotFin_scale_left
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:53:27.857925+00:00
-- url     : https://prove2.me/submissions/1f442e61-f9ac-418f-822b-1e6464beb21b

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy Airr_8QKBGF SchurGramHouseholderPEnergy

theorem solution : {d : Nat} → (s : Int) → (a b : Fin d → Int) →
    dotFin (fun i => s * a i) b = s * dotFin a b := by
  intro d
  induction d with
  | zero =>
    intro s a b
    simp [dotFin]
  | succ d ih =>
    intro s a b
    simp only [dotFin]
    rw [ih s (fun i : Fin d => a i.succ) (fun i : Fin d => b i.succ)]
    rw [Int.mul_assoc, Int.mul_add]
