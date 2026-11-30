-- Prove2me | solution 1 for FactorialHypergraph.chi5_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:33:48.796787+00:00
-- url     : https://prove2.me/submissions/90155b7a-9274-4e41-91e3-c385d83e55ec

import Definitions.hex_29.hex_b3.Def_FactorialHypergraph_MertensAux
import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Theorems.hex_98.hex_74.Thm_FactorialHypergraph_chi5_congr

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (m n : ℕ) : chi5 (m * n) = chi5 m * chi5 n := by
  have e1 : chi5 m = chi5 (m % 5) := chi5_congr (by omega)
  have e2 : chi5 n = chi5 (n % 5) := chi5_congr (by omega)
  have e3 : chi5 (m * n) = chi5 ((m % 5) * (n % 5)) := chi5_congr (Nat.mul_mod m n 5)
  have hm : m % 5 < 5 := Nat.mod_lt _ (by norm_num)
  have hn : n % 5 < 5 := Nat.mod_lt _ (by norm_num)
  rw [e1, e2, e3]
  interval_cases h1 : (m % 5) <;> interval_cases h2 : (n % 5) <;> norm_num [chi5]
end FactorialHypergraph
