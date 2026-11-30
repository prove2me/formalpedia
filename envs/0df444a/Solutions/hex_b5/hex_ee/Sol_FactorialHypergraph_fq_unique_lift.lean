-- Prove2me | solution 1 for FactorialHypergraph.fq_unique_lift
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:32:13.607961+00:00
-- url     : https://prove2.me/submissions/89c0b71d-81cf-4c04-a382-b1acd87682b9

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Theorems.hex_ea.hex_30.Thm_FactorialHypergraph_fq_unique_lift_aux

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {p a i j : ℕ} (hp : p.Prime) (hp5 : p ≠ 5) (ha : 1 ≤ a)
    (hi : p ^ a ∣ fq i) (hj : p ^ a ∣ fq j) (hij : i ≡ j [MOD p]) : i ≡ j [MOD p ^ a] := by
  rcases le_total j i with h | h
  · exact fq_unique_lift_aux hp hp5 ha h hi hj hij
  · exact (fq_unique_lift_aux hp hp5 ha h hj hi hij.symm).symm
end FactorialHypergraph
