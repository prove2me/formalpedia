-- Prove2me | solution 1 for FactorialHypergraph.isRough_five_329
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T16:28:41.209979+00:00
-- url     : https://prove2.me/submissions/f70b6e5f-2a37-4c55-af00-25660001a7be

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_a4.hex_f0.Def_FactorialHypergraph_Example329

set_option autoImplicit true
open FactorialHypergraph
namespace FactorialHypergraph
theorem _root_.solution : IsRough 5 329 := by
  intro p hp hpd
  by_contra hcon
  push_neg at hcon
  have h2 := hp.two_le
  interval_cases p <;> revert hpd <;> decide
end FactorialHypergraph
