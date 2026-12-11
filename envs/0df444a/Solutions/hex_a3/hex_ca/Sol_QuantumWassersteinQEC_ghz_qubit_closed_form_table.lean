-- Prove2me | solution 1 for QuantumWassersteinQEC.ghz_qubit_closed_form_table
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:51:22.50802+00:00
-- url     : https://prove2.me/submissions/8b44ac64-29f2-4a3d-a6d5-052460ea83b1

import Definitions.hex_3b.hex_d6.Def_QuantumWassersteinQEC_8Q888V

open QuantumWassersteinQEC QuantumWassersteinQEC.QuadInt

theorem solution :
    ([2, 3, 4, 5] : List Nat).all (fun n =>
      ghzQubitMismatchSum n == ghzQubitBinomMismatch n) = true ∧
    ([2, 3, 4, 5, 6, 7, 8, 9, 10] : List Nat).all (fun n =>
      2 * (ghzQubitBinomMismatch n + 1) ==
      n * (2 ^ n) - 2 * n * binom (n - 1) (n / 2) + 2) = true := by
  decide
