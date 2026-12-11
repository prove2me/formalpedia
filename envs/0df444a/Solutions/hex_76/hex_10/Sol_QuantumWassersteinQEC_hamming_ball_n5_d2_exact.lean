-- Prove2me | solution 1 for QuantumWassersteinQEC.hamming_ball_n5_d2_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:49:45.652211+00:00
-- url     : https://prove2.me/submissions/d863f754-f64d-474e-a9ff-cc4213b93fb1

import Definitions.hex_3b.hex_d6.Def_QuantumWassersteinQEC_8Q888V

open QuantumWassersteinQEC QuantumWassersteinQEC.QuadInt

theorem solution :
    let d5 : Nat := 2 ^ 5
    let b0 : Nat := 1
    let b1 : Nat := 1 + 5 * (2 ^ 2 - 1)
    let b2 : Nat := 1 + 5 * (2 ^ 2 - 1) + 10 * (2 ^ 2 - 1) ^ 2
    b0 = 1 ∧ b1 = 16 ∧ d5 ≤ b2 ∧ (d5 - b0) + (d5 - b1) = 47 ∧ d5 = 32 := by
  decide
