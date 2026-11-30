-- Prove2me | solution 1 for FactorialHypergraph.rootCount_of_mem_sievePrimes
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:20:07.793951+00:00
-- url     : https://prove2.me/submissions/c8827d5a-7bf6-45d1-ae02-576bf679633f

import Definitions.hex_83.hex_bb.Def_FactorialHypergraph_A3Euler
import Definitions.hex_c6.hex_a6.Def_FactorialHypergraph_MertensLower
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_3f.hex_d4.Def_FactorialHypergraph_A3Product
import Theorems.hex_13.hex_b5.Thm_FactorialHypergraph_mem_sievePrimes
import Theorems.hex_12.hex_c3.Thm_FactorialHypergraph_ne_two_five_of_mem_sievePrimes
import Theorems.hex_5f.hex_39.Thm_FactorialHypergraph_chi5_eq_one_iff
import Theorems.hex_72.hex_8d.Thm_FactorialHypergraph_rootCount_prime_eq_two
import Theorems.hex_a7.hex_44.Thm_FactorialHypergraph_rootCount_prime_pow_eq_zero


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {m ℓ : ℕ} {z : ℝ} (h : ℓ ∈ sievePrimes m z) :
    (if ℓ % 5 = 1 ∨ ℓ % 5 = 4 then rootCount ℓ = 2 else rootCount ℓ = 0) := by
  obtain ⟨-, hp, -⟩ := mem_sievePrimes.mp h
  obtain ⟨-, h5⟩ := ne_two_five_of_mem_sievePrimes h
  split_ifs with hchi
  · exact rootCount_prime_eq_two hp ((chi5_eq_one_iff ℓ).mpr hchi)
  · have := rootCount_prime_pow_eq_zero hp h5 (by simpa [chi5_eq_one_iff] using hchi) le_rfl
    simpa using this
end FactorialHypergraph
