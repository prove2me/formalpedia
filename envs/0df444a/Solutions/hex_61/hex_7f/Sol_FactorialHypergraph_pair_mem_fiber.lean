-- Prove2me | solution 1 for FactorialHypergraph.pair_mem_fiber
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:32:24.956216+00:00
-- url     : https://prove2.me/submissions/68e20740-9454-4a4c-8936-499561b66f1d

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_94.hex_43.Def_FactorialHypergraph_CollisionCriterion
import Theorems.hex_2d.hex_88.Thm_FactorialHypergraph_factorial_modEq_of_dvd_fq
import Theorems.hex_f8.hex_c5.Thm_FactorialHypergraph_mem_V
import Theorems.hex_7f.hex_c0.Thm_FactorialHypergraph_mem_fiber


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {L i q : ℕ} (h : q ∣ fq i) (hi : 2 ≤ i) (hiL : i + 2 ≤ L) :
    i ∈ fiber L q i.factorial ∧ (i + 2) ∈ fiber L q i.factorial := by
  refine ⟨?_, ?_⟩
  · exact mem_fiber.mpr ⟨mem_V.mpr ⟨hi, by omega⟩, Nat.ModEq.refl _⟩
  · exact mem_fiber.mpr ⟨mem_V.mpr ⟨by omega, hiL⟩, (factorial_modEq_of_dvd_fq h).symm⟩
end FactorialHypergraph
