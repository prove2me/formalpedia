-- Prove2me | solution 1 for FactorialHypergraph.gMaj_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:23:36.30632+00:00
-- url     : https://prove2.me/submissions/c3541ede-bd83-45ac-833b-d92c9b508e66

import Definitions.hex_47.hex_5c.Def_FactorialHypergraph_A3Mertens
import Definitions.hex_9e.hex_46.Def_FactorialHypergraph_QuadraticRoots
import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_25.hex_e6.Def_FactorialHypergraph_A3Roots

set_option autoImplicit true
open FactorialHypergraph
open Finset
namespace FactorialHypergraph
theorem _root_.solution : gMaj 1 = 1 := by simp [gMaj]
end FactorialHypergraph
