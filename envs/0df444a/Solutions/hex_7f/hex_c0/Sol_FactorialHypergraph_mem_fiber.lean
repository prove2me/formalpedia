-- Prove2me | solution 1 for FactorialHypergraph.mem_fiber
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:33:17.229069+00:00
-- url     : https://prove2.me/submissions/85fb1eae-5718-4982-b45f-4d29814fb861

import Mathlib
import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {L q a k : ℕ} :
    k ∈ fiber L q a ↔ k ∈ V L ∧ k.factorial ≡ a [MOD q] := by
  simp [fiber, Finset.mem_filter]
end FactorialHypergraph
