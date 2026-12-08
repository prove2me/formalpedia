-- Prove2me | solution 1 for ApproxNashCore.sumFin_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T20:13:03.164564+00:00
-- url     : https://prove2.me/submissions/f09c0944-6b3d-4d7b-8a89-2e12133d23fc

import Definitions.hex_2b.hex_6d.Def_ApproxNashCore_8X7R1F

open ApproxNashCore

theorem solution {n : Nat} : sumFin (fun _ : Fin n => (0 : Int)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => unfold sumFin; dsimp only; rw [ih]; omega
