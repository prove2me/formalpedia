-- Prove2me | solution 1 for FactorialHypergraph.two_not_dvd_fq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:31:10.404031+00:00
-- url     : https://prove2.me/submissions/2b71bc33-d357-45f8-a05e-a771cf7b9b25

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution (i : ℕ) : ¬ (2 ∣ fq i) := by
  intro h
  have h0 : ((fq i : ℕ) : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
  rw [fq] at h0
  push_cast at h0
  revert h0
  generalize ((i : ℕ) : ZMod 2) = x
  revert x
  decide
end FactorialHypergraph
