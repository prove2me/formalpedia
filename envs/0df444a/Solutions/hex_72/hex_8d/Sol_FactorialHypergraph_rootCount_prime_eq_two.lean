-- Prove2me | solution 1 for FactorialHypergraph.rootCount_prime_eq_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:12:29.294737+00:00
-- url     : https://prove2.me/submissions/a61cdbd4-2a3f-416f-8a6f-9f04c9b8f19b

import Definitions.hex_47.hex_5c.Def_FactorialHypergraph_A3Mertens
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Theorems.hex_ea.hex_09.Thm_FactorialHypergraph_rootCount_eq_one_add_chi5


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {p : ℕ} (hp : p.Prime) (hchi : chi5 p = 1) :
    rootCount p = 2 := by
  have h := rootCount_eq_one_add_chi5 hp
  rw [hchi] at h
  have : (rootCount p : ℝ) = 2 := by linarith
  exact_mod_cast this
end FactorialHypergraph
