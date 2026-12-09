-- Prove2me | solution 1 for PauliWeylQuantumRicci.bloch_convex_combination_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T22:10:51.308681+00:00
-- url     : https://prove2.me/submissions/bbe9e02c-9f83-4aa7-a717-35e2107084b9

import Definitions.hex_18.hex_b1.Def_PauliWeylQuantumRicci_97STG2
import Theorems.hex_1a.hex_ea.Thm_PauliWeylQuantumRicci_bloch_D0_nonneg
import Theorems.hex_cd.hex_b2.Thm_PauliWeylQuantumRicci_bloch_phi1_nonneg

open PauliWeylQuantumRicci

theorem solution (d1 d2 w3 r1 r2 r3 v1 v2 v3 p q : Int)
    (hd1 : 0 ≤ d1) (hd2 : 0 ≤ d2) (hw3 : 0 ≤ w3) (hp : 0 ≤ p) (hpq : p ≤ q) :
    0 ≤ p * blochQ1 d1 d2 w3 v2 v3 + (q - p) * blochQ0Twice d1 d2 w3 r1 r2 r3 v1 v2 v3 := by
  have h1 := Int.mul_nonneg hp (bloch_phi1_nonneg d1 d2 w3 v2 v3 hd1 hd2 hw3)
  have h2 := Int.mul_nonneg (by omega : 0 ≤ q - p) (bloch_D0_nonneg d1 d2 w3 r1 r2 r3 v1 v2 v3 hd1 hd2 hw3)
  omega
