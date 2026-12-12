-- Prove2me | solution 1 for IsingPottsLadderV4.sumFin_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:41:22.75718+00:00
-- url     : https://prove2.me/submissions/44e4ee46-a297-4c40-bb08-4b7e2189a720

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH

open IsingPottsLadderV4

theorem solution (m : Nat) : sumFin (fun _ => (0 : Int)) m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [sumFin, ih]; omega
