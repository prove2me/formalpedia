-- Prove2me | solution 2 for SchurWeylQmc.qutrit_bipartite_collapse_dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:10:12.147168+00:00
-- url     : https://prove2.me/submissions/28262bda-8c1a-425a-97b8-ee102ece4874

import Definitions.hex_27.hex_b2.Def_SchurWeylQmc_9VE9T0

open SchurWeylQmc

theorem solution (a b : Int) (_hab : a ≥ b) (hb : b ≥ 1) :
    min a (2 * b) = b ↔ a = b := by
  omega
