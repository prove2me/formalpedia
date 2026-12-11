-- Prove2me | solution 2 for SchurWeylQmc.kn_entanglement_excess_divisible
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:10:36.104398+00:00
-- url     : https://prove2.me/submissions/eabb931c-eb20-45db-9650-7f179d5af5a6

import Definitions.hex_27.hex_b2.Def_SchurWeylQmc_9VE9T0

open SchurWeylQmc

theorem solution (q d : Int) :
    let n := q * d
    let qmc4 := n * (n - 1) - q * d * (q - d)
    let prod4 := q * q * d * (d - 1)
    qmc4 - prod4 = n * (d - 1) := by
  grind
