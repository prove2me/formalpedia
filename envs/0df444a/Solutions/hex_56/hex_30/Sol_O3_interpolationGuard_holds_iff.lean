-- Prove2me | solution 1 for O3.interpolationGuard_holds_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:32:06.681842+00:00
-- url     : https://prove2.me/submissions/254cc143-d36f-404f-8f58-f3953ba289fb

import Definitions.hex_4e.hex_a8.Def_O3_Foundation
import Definitions.hex_e0.hex_87.Def_O3_Oracle

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution (fi fj pairing gradDiffSq M : ℝ) :
    (interpolationGuard fi fj pairing gradDiffSq M).Holds ↔
      0 ≤ fi - fj - pairing - gradDiffSq / (2 * M) := by
  rfl
end O3
