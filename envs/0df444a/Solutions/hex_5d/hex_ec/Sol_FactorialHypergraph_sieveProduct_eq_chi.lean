-- Prove2me | solution 1 for FactorialHypergraph.sieveProduct_eq_chi
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:29:25.172137+00:00
-- url     : https://prove2.me/submissions/7445b037-970c-4d0c-b3ef-1cd031913fc0

import Definitions.hex_83.hex_bb.Def_FactorialHypergraph_A3Euler
import Definitions.hex_c6.hex_a6.Def_FactorialHypergraph_MertensLower
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_3f.hex_d4.Def_FactorialHypergraph_A3Product
import Theorems.hex_96.hex_53.Thm_FactorialHypergraph_rootCount_of_mem_sievePrimes

set_option autoImplicit true
open FactorialHypergraph
open Finset
open scoped Classical
namespace FactorialHypergraph
theorem _root_.solution (m : ℕ) (z : ℝ) :
    sieveProduct m z = ∏ ℓ ∈ sievePrimes m z with (ℓ % 5 = 1 ∨ ℓ % 5 = 4),
      (1 - 2 / (ℓ : ℝ)) := by
  rw [sieveProduct, Finset.prod_filter]
  refine Finset.prod_congr rfl (fun ℓ hl => ?_)
  have h := rootCount_of_mem_sievePrimes hl
  split_ifs at h ⊢ with hchi
  · rw [h]; norm_num
  · rw [h]; norm_num
end FactorialHypergraph
