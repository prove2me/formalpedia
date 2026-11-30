-- Prove2me | solution 1 for N4Code.argminType_eq_col3
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T00:36:57.166068+00:00
-- url     : https://prove2.me/submissions/16a1f3af-ba1e-4d19-8ca3-449c195f3481

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n : ℕ} (C : Code n)
    (h : count C 3 ≤ count C 5 ∧ count C 3 ≤ count C 6) : argminType C = col3 := by
  simp [argminType, h]
end N4Code
