-- Prove2me | solution 1 for FactorialHypergraph.goodSet_five_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:17:59.991438+00:00
-- url     : https://prove2.me/submissions/0fb726e4-4e43-4c71-a190-a5e0c484121e

import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions
import Definitions.hex_a4.hex_f0.Def_FactorialHypergraph_Example329
import Theorems.hex_02.hex_ff.Thm_FactorialHypergraph_mem_goodSet_329

set_option autoImplicit true
open FactorialHypergraph
namespace FactorialHypergraph
theorem _root_.solution : (goodSet 5).Nonempty := ⟨329, mem_goodSet_329⟩
end FactorialHypergraph
