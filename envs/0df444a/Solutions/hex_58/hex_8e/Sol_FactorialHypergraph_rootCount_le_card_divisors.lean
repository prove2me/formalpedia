-- Prove2me | solution 1 for FactorialHypergraph.rootCount_le_card_divisors
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:38:24.68269+00:00
-- url     : https://prove2.me/submissions/cc9b1d53-aa74-47a2-8653-7ad44d9dce80

import Definitions.hex_47.hex_5c.Def_FactorialHypergraph_A3Mertens
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Theorems.hex_12.hex_6a.Thm_FactorialHypergraph_rootCount_prime_pow_le_two
import Theorems.hex_2e.hex_05.Thm_FactorialHypergraph_rootCount_eq_factorization_prod

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {m : ℕ} (hm : m ≠ 0) :
    rootCount m ≤ m.divisors.card := by
  classical
  rw [rootCount_eq_factorization_prod hm, Nat.card_divisors hm, Finsupp.prod,
    Nat.support_factorization]
  refine Finset.prod_le_prod' ?_
  intro p hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hk : 1 ≤ m.factorization p := (Nat.Prime.factorization_pos_of_dvd hpp hm
    (Nat.dvd_of_mem_primeFactors hp))
  exact le_trans (rootCount_prime_pow_le_two hpp hk) (by omega)
end FactorialHypergraph
