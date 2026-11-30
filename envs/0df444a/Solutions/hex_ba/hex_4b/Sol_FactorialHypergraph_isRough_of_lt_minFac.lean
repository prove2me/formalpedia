-- Prove2me | solution 1 for FactorialHypergraph.isRough_of_lt_minFac
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:37:50.324128+00:00
-- url     : https://prove2.me/submissions/2ec6780e-b3f5-4dac-8e68-452adea2b44b

import Mathlib
import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution {L n : ℕ} (h : L < n.minFac) : IsRough L n := by
  intro p hp hpn
  exact lt_of_lt_of_le h (Nat.minFac_le_of_dvd hp.two_le hpn)
end FactorialHypergraph
