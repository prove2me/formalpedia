-- Prove2me | solution 1 for FactorialHypergraph.Gpoly_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:18:17.419969+00:00
-- url     : https://prove2.me/submissions/2d5529fc-642f-4719-9eba-86c36e61efe7

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {m a : ℕ} (hm : 0 < m) (_hdvd : m ∣ fq a) (t : ℕ) :
    Gpoly m a t = m * t ^ 2 + (2 * a + 3) * t + fq a / m := by
  have h : fq (a + m * t) = m * (m * t ^ 2 + (2 * a + 3) * t) + fq a := by
    unfold fq; ring
  unfold Gpoly
  rw [h, Nat.mul_add_div hm]
end FactorialHypergraph
