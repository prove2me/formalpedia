-- Prove2me | solution 1 for FactorialHypergraph.Gpoly_discriminant
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:18:33.233609+00:00
-- url     : https://prove2.me/submissions/6ccfbf55-fe37-483b-829d-2adc35390aef

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local
import Theorems.hex_22.hex_61.Thm_FactorialHypergraph_Gpoly_spec
import Theorems.hex_35.hex_a8.Thm_FactorialHypergraph_four_mul_fq_add_five


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {m a : ℕ} (hdvd : m ∣ fq a) (t : ℕ) :
    4 * m * Gpoly m a t + 5 = (2 * (a + m * t) + 3) ^ 2 := by
  calc 4 * m * Gpoly m a t + 5 = 4 * (m * Gpoly m a t) + 5 := by ring
    _ = 4 * fq (a + m * t) + 5 := by rw [Gpoly_spec hdvd t]
    _ = (2 * (a + m * t) + 3) ^ 2 := four_mul_fq_add_five _
end FactorialHypergraph
