-- Prove2me | solution 1 for AsymptoticMMSCore.sumFin_le_sumFin
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T21:46:26.641536+00:00
-- url     : https://prove2.me/submissions/0b85af5a-7e25-4433-95b2-150c85966df4

import Definitions.hex_ed.hex_80.Def_AsymptoticMMSCore_94RA75

open AsymptoticMMSCore

theorem solution {n : Nat} (f g : Fin n → Int) (h : ∀ i, f i ≤ g i) :
    sumFin f ≤ sumFin g := by
  induction n with
  | zero => unfold sumFin; omega
  | succ n ih =>
    unfold sumFin
    have h1 := ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc)
    have h2 := h (Fin.last n)
    omega
