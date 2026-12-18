-- Prove2me | solution 1 for GlobalTheory.T.poincareDeRhamDuality_abelianScheme
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T03:09:11.74734+00:00
-- url     : https://prove2.me/submissions/a0302f8a-aa44-4fe5-a952-1165102150b6

import Mathlib
import Definitions.hex_23.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareDeRhamDualityAbelianScheme
import Definitions.hex_57.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PoincareDeRhamDuality_77844eca5689d026
import Definitions.hex_25.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareDeRhamDualityAbelianSchemeStatement
import Theorems.hex_db.hex_c3.Thm_GlobalTheory_poincareDeRhamDuality


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.PoincareDeRhamDuality := by
  first | exact @GlobalTheory.poincareDeRhamDuality | exact GlobalTheory.poincareDeRhamDuality | (intros; apply GlobalTheory.poincareDeRhamDuality <;> assumption)
end _root_.GlobalTheory.T
