-- Prove2me | solution 1 for FactorialHypergraph.fq_modEq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:47:37.978319+00:00
-- url     : https://prove2.me/submissions/a3a8e6d5-3399-4a80-9d00-5ae1c7c8f582

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {m i j : ℕ} (h : i ≡ j [MOD m]) : fq i ≡ fq j [MOD m] := by
  simp only [fq]
  exact ((h.pow 2).add ((Nat.ModEq.refl 3).mul h)).add (Nat.ModEq.refl 1)
end FactorialHypergraph
