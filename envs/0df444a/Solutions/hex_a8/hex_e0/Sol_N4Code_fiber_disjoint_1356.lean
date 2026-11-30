-- Prove2me | solution 1 for N4Code.fiber_disjoint_1356
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:23:12.04114+00:00
-- url     : https://prove2.me/submissions/70057f6c-a73e-4932-a91f-08711d430e4a

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n) {i j : ℕ}
    (hij : i ≠ j) : Disjoint (fiber C i) (fiber C j) := by
  rw [Finset.disjoint_left]
  intro u hu huj
  have hi : colVal (C u) = i := (Finset.mem_filter.mp hu).2
  have hj : colVal (C u) = j := (Finset.mem_filter.mp huj).2
  exact hij (hi.symm.trans hj)
end N4Code
