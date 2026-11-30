-- Prove2me | solution 1 for LateralTheory.Fin.BigCorner.etale_big_corner_statement_holds_assembled
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:01:50.931811+00:00
-- url     : https://prove2.me/submissions/b787e92c-21b6-4bb5-9a96-29864a245a7c

import Definitions.hex_42.hex_55.Def_Development_EtaleCohomology_DivisorCycles_BigCorner2
import Definitions.hex_bc.hex_48.Def_Development_EtaleCohomology_DivisorCycles_FinBigCorner
import Theorems.hex_7a.hex_95.Thm_P2M_LateralTheory_DivDb_BigCorner__BigCorner_of_c3f8c3653e86


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.BigCorner
namespace LateralTheory.Fin.BigCorner
theorem _root_.solution : LateralTheory.DivDb.BigCorner := by
  apply LateralTheory.DivDb.BigCorner₂.BigCorner_of
end LateralTheory.Fin.BigCorner
