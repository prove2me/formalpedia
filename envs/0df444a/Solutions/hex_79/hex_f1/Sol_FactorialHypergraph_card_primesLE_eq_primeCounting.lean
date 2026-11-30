-- Prove2me | solution 1 for FactorialHypergraph.card_primesLE_eq_primeCounting
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:50:55.357055+00:00
-- url     : https://prove2.me/submissions/ed94cdf0-fab9-4ac7-aee2-626c95b7a145

import Definitions.hex_38.hex_de.Def_FactorialHypergraph_LargePrimeFactors
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Definitions.hex_49.hex_28.Def_FactorialHypergraph_PrimeCountingUpper

set_option autoImplicit true
open FactorialHypergraph
open Filter Chebyshev
namespace FactorialHypergraph
theorem _root_.solution (n : ℕ) : (primesLE n).card = Nat.primeCounting n := by
  simp [primesLE, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
end FactorialHypergraph
