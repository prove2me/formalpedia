-- Prove2me | solution 1 for IsingPottsLadderV4.listSum_natStates
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:45:49.878603+00:00
-- url     : https://prove2.me/submissions/1473e88f-d096-437e-bec7-2defd8924227

import Definitions.hex_d1.hex_ae.Def_IsingPottsLadderV4_80HRKH
import Theorems.hex_62.hex_2c.Thm_IsingPottsLadderV4_listSum_append

open IsingPottsLadderV4

theorem solution (f : Nat → Int) (m : Nat) :
    listSum f (natStates m) = sumFin f m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [natStates, listSum_append, listSum, ih, sumFin]
    omega
