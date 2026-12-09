-- Prove2me | solution 1 for PauliWeylQuantumRicci.ancilla_1q_B_minus_lam1_A_factor
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:11:08.149319+00:00
-- url     : https://prove2.me/submissions/a6aa32f2-17aa-453c-a6c2-7a8cf85ce47b

import Definitions.hex_18.hex_b1.Def_PauliWeylQuantumRicci_97STG2

open PauliWeylQuantumRicci

theorem solution (w1 w2 w3 b c : Int) :
    ancillaB1 w1 w2 w3 b c - 2 * (w2 + w3) * ancillaA1 w1 w2 w3 b c =
    2 * w1 * (w1 - w2 + w3) * ((b - c) * (b - c)) - 2 * w2 * w3 * (3 * b + c) * (b - c) := by
  unfold ancillaA1 ancillaB1
  grind
