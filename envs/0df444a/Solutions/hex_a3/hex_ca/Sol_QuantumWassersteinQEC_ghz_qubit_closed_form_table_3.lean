-- Prove2me | solution 3 for QuantumWassersteinQEC.ghz_qubit_closed_form_table
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T02:20:29.209741+00:00
-- url     : https://prove2.me/submissions/17bba929-daea-47f3-bde7-273a527e8f09

import Definitions.hex_3b.hex_d6.Def_QuantumWassersteinQEC_8Q888V

open QuantumWassersteinQEC QuantumWassersteinQEC.QuadInt
set_option maxRecDepth 200000
set_option maxHeartbeats 0
theorem solution :
    ([2, 3, 4, 5] : List Nat).all (fun n =>
      ghzQubitMismatchSum n == ghzQubitBinomMismatch n) = true ∧
    ([2, 3, 4, 5, 6, 7, 8, 9, 10] : List Nat).all (fun n =>
      2 * (ghzQubitBinomMismatch n + 1) ==
      n * (2 ^ n) - 2 * n * binom (n - 1) (n / 2) + 2) = true := by
  first | rfl | decide
