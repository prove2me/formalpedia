-- Prove2me | solution 1 for Airr_8QKBGF.SchurGramHouseholderPEnergy.dotFin_zero_left
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:54:13.923217+00:00
-- url     : https://prove2.me/submissions/bb56b154-49d8-4932-ac46-e282af6f54b9

import Definitions.hex_40.hex_ed.Def_SchurGramHouseholderPEnergy_8QKBGF

open Airr_8QKBGF.SchurGramHouseholderPEnergy

theorem solution : {d : Nat} → (b : Fin d → Int) →
    dotFin (fun _ => 0) b = 0 := by
  intro d
  induction d with
  | zero => intro b; rfl
  | succ d ih =>
    intro b
    rw [dotFin, Int.zero_mul, ih, Int.zero_add]
