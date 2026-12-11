-- Prove2me | solution 1 for SchurWeylQmc.small_graph_shifts_and_plateaus
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:12:11.759051+00:00
-- url     : https://prove2.me/submissions/ff1c15e7-bd30-435c-ba41-1bc31c9b9cad

import Definitions.hex_27.hex_b2.Def_SchurWeylQmc_9VE9T0

open SchurWeylQmc

theorem solution :
    (5 - 4 : Int) = 1 ∧
    (6 - 5 : Int) = 1 ∧
    (9 - 7 : Int) = 2 ∧
    (6 * (6 + 1) / 2 : Nat) = 21 ∧
    (6 * (6 + 2) / 2 : Nat) = 24 ∧
    (6 * (6 + 3) / 2 : Nat) = 27 := by
  decide
