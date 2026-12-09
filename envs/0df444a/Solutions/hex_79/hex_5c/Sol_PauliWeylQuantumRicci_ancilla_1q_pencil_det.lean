-- Prove2me | solution 1 for PauliWeylQuantumRicci.ancilla_1q_pencil_det
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:11:25.051236+00:00
-- url     : https://prove2.me/submissions/c9c3057d-154e-426a-bd0b-94cbf73affaf

import Definitions.hex_18.hex_b1.Def_PauliWeylQuantumRicci_97STG2

open PauliWeylQuantumRicci

theorem solution (w1 w2 w3 : Int) :
    ancillaD00 w1 w2 w3 * ancillaD11 w1 w2 w3 - ancillaD01 w1 w2 w3 * ancillaD01 w1 w2 w3 =
    -16 * (w2 * w2) * (w3 * w3) := by
  unfold ancillaD00 ancillaD01 ancillaD11
  grind
