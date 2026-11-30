-- Prove2me | solution 1 for FactorialHypergraph.legendreSym_five_eq_chi5
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:33:50.741615+00:00
-- url     : https://prove2.me/submissions/e4b8a409-6be7-476c-9e1e-0b63ad36292f

import Definitions.hex_1f.hex_e3.Def_FactorialHypergraph_MertensCharacter
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (n : ℕ) : ((legendreSym 5 n : ℤ) : ℝ) = chi5 n := by
  have hmod : legendreSym 5 (n : ℤ) = legendreSym 5 ((n % 5 : ℕ) : ℤ) := by
    rw [legendreSym.mod 5 (n : ℤ)]
    norm_num [Int.natCast_mod]
  have h5 : n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 2 ∨ n % 5 = 3 ∨ n % 5 = 4 := by omega
  rw [hmod]
  rcases h5 with h | h | h | h | h <;> rw [h] <;> norm_num [chi5, h]
end FactorialHypergraph
