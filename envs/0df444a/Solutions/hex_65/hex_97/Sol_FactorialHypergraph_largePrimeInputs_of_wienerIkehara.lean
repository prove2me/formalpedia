-- Prove2me | solution 1 for FactorialHypergraph.largePrimeInputs_of_wienerIkehara
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:33:32.09636+00:00
-- url     : https://prove2.me/submissions/4b549c78-e5f3-4e30-8244-0d985363a3f5

import Definitions.hex_44.hex_22.Def_FactorialHypergraph_MertensRoots
import Definitions.hex_49.hex_28.Def_FactorialHypergraph_PrimeCountingUpper
import Definitions.hex_62.hex_72.Def_FactorialHypergraph_A2Assembly
import Theorems.hex_1b.hex_c4.Thm_FactorialHypergraph_largePrimeInputs_of_primeCountingUpper
import Theorems.hex_9a.hex_a0.Thm_FactorialHypergraph_primeCountingUpper_of_wienerIkehara


set_option autoImplicit true
open FactorialHypergraph
namespace FactorialHypergraph
theorem _root_.solution (hWI : WienerIkeharaTheorem) : LargePrimeInputs :=
  largePrimeInputs_of_primeCountingUpper (primeCountingUpper_of_wienerIkehara hWI)
end FactorialHypergraph
