-- Prove2me | solution 1 for N4Code.count_swap12Code_five
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:15:00.263591+00:00
-- url     : https://prove2.me/submissions/224037ab-f743-4566-b6c3-e35bd8698c72

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI
import Theorems.hex_1c.hex_c9.Thm_N4Code_swapVal12_idem
import Theorems.hex_cf.hex_28.Thm_N4Code_colVal_swap12Code
import Theorems.hex_b1.hex_74.Thm_N4Code_count_involution_map


set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n)
    (htypes : ∀ u : Fin n, colVal (C u) = 1 ∨ colVal (C u) = 3 ∨
      colVal (C u) = 5 ∨ colVal (C u) = 6) :
    count (swap12Code C) 5 = count C 3 := by
  simpa [swapVal12] using
    (count_involution_map C (swap12Code C) swapVal12 (colVal_swap12Code C htypes) swapVal12_idem 5)
end N4Code
