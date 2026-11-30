-- Prove2me | solution 2 for FactorialHypergraph.card_primesLE_eq_primeCounting
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T02:53:04.152532+00:00
-- url     : https://prove2.me/submissions/ef90df9c-a17e-4ce7-9c85-ba2e479c55f5

import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Definitions.hex_49.hex_28.Def_FactorialHypergraph_PrimeCountingUpper
set_option autoImplicit true
open FactorialHypergraph
open Filter Chebyshev

theorem solution (n : ℕ) : (primesLE n).card = Nat.primeCounting n := by
  simp [primesLE, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

