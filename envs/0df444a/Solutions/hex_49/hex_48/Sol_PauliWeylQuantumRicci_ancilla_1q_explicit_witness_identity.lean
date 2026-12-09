-- Prove2me | solution 1 for PauliWeylQuantumRicci.ancilla_1q_explicit_witness_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:11:53.330862+00:00
-- url     : https://prove2.me/submissions/7a46fb91-0ec5-4b8b-85ce-933e6ff4d9f6

import Definitions.hex_18.hex_b1.Def_PauliWeylQuantumRicci_97STG2
import Theorems.hex_4d.hex_31.Thm_PauliWeylQuantumRicci_ancilla_1q_B_minus_lam1_A_factor

open PauliWeylQuantumRicci

theorem solution (w1 w2 w3 : Int) :
    let K := w1 * (w1 - w2 + w3)
    let b := K + 2 * w2 * w3
    let c := K
    ancillaB1 w1 w2 w3 b c - 2 * (w2 + w3) * ancillaA1 w1 w2 w3 b c =
    -8 * (w2 * w2) * (w3 * w3) * (K + 3 * w2 * w3) := by
  dsimp only
  rw [ancilla_1q_B_minus_lam1_A_factor]
  grind
