-- Prove2me | solution 1 for FactorialHypergraph.Gpoly_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:40:41.170125+00:00
-- url     : https://prove2.me/submissions/7c860d58-f26a-49b1-9460-c430ad570cb2

import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots
import Definitions.hex_61.hex_3d.Def_FactorialHypergraph_A3Local
import Theorems.hex_22.hex_61.Thm_FactorialHypergraph_Gpoly_spec
import Theorems.hex_35.hex_a1.Thm_FactorialHypergraph_fq_pos


set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {m a : ℕ} (_hm : 0 < m) (hdvd : m ∣ fq a) (t : ℕ) : 0 < Gpoly m a t := by
  by_contra hcon
  push_neg at hcon
  have h0 : Gpoly m a t = 0 := by omega
  have := Gpoly_spec hdvd t
  rw [h0, Nat.mul_zero] at this
  exact (fq_pos (a + m * t)).ne this
end FactorialHypergraph
