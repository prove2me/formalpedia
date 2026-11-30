-- Prove2me | solution 1 for O3.pairing_symm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:09:32.578308+00:00
-- url     : https://prove2.me/submissions/5a846489-afd0-4601-989e-2488031d8e97

import Definitions.hex_a5.hex_2e.Def_O3_Stage9Execution
import Definitions.hex_0e.hex_16.Def_O3_Stage9Pairing
import Definitions.hex_38.hex_aa.Def_O3_Stage9Certificate
import Definitions.hex_02.hex_f5.Def_O3_Stage9FiniteDataOGMG

set_option autoImplicit true
open scoped BigOperators
open O3
namespace O3
theorem _root_.solution {d : ℕ} (x y : Vec d) : pairing x y = pairing y x := by
  unfold pairing
  apply Finset.sum_congr rfl
  intro i _
  ring
end O3
