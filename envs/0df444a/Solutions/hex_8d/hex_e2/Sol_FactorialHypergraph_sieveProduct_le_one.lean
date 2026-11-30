-- Prove2me | solution 1 for FactorialHypergraph.sieveProduct_le_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:22:33.237527+00:00
-- url     : https://prove2.me/submissions/266e607b-4dca-45fd-baaf-d8908c31478d

import Definitions.hex_83.hex_bb.Def_FactorialHypergraph_A3Euler
import Definitions.hex_c6.hex_a6.Def_FactorialHypergraph_MertensLower
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_3f.hex_d4.Def_FactorialHypergraph_A3Product
import Theorems.hex_1a.hex_46.Thm_FactorialHypergraph_sieveProduct_factor_mem

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {m : ℕ} {z : ℝ} : sieveProduct m z ≤ 1 := by
  calc sieveProduct m z ≤ ∏ _ℓ ∈ sievePrimes m z, (1 : ℝ) :=
        Finset.prod_le_prod (fun ℓ hl => (sieveProduct_factor_mem hl).1.le)
          (fun ℓ hl => (sieveProduct_factor_mem hl).2)
    _ = 1 := Finset.prod_const_one
end FactorialHypergraph
