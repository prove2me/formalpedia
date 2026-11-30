-- Prove2me | solution 1 for FactorialHypergraph.total_mass_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:36:21.720679+00:00
-- url     : https://prove2.me/submissions/7d45ac3c-03b4-40ab-a732-00bcef9c8f1d

import Definitions.hex_75.hex_2d.Def_FactorialHypergraph_A3Sieve
import Definitions.hex_da.hex_d5.Def_FactorialHypergraph_A3SieveAudit

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {A : Finset ℕ} {a : ℕ → ℝ} (ha : ∀ n, 0 ≤ a n) :
    0 ≤ ∑ n ∈ A, a n := Finset.sum_nonneg (fun n _ => ha n)
end FactorialHypergraph
