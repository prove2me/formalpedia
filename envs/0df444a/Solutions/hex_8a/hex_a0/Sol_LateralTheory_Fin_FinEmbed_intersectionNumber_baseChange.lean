-- Prove2me | solution 1 for LateralTheory.Fin.FinEmbed.intersectionNumber_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:01:29.105351+00:00
-- url     : https://prove2.me/submissions/b59afc51-c15c-4a33-ab20-4c382ac017e1

import Definitions.hex_96.hex_b5.Def_Development_EtaleCohomology_DivisorCycles_FinEmbedPf
import Definitions.hex_94.hex_12.Def_Development_EtaleCohomology_DivisorCycles_FinFinEmbed
import Theorems.hex_75.hex_ee.Thm_LateralTheory_Fin_FinEmbed_etale_semisimple_finite_embedding_holds_assembled

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.FinEmbed
namespace LateralTheory.Fin.FinEmbed
theorem _root_.solution : LateralTheory.DivDb.FinEmbed := etale_semisimple_finite_embedding_holds_assembled
end LateralTheory.Fin.FinEmbed
