-- Prove2me | solution 1 for LateralTheory.Fin.FinEmbed.etale_semisimple_finite_embedding_holds_assembled
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:59:50.900069+00:00
-- url     : https://prove2.me/submissions/7ba6312e-ce28-4c5b-8fd4-92bd8c29969e

import Definitions.hex_96.hex_b5.Def_Development_EtaleCohomology_DivisorCycles_FinEmbedPf
import Definitions.hex_94.hex_12.Def_Development_EtaleCohomology_DivisorCycles_FinFinEmbed
import Theorems.hex_9e.hex_c7.Thm_LateralTheory_DivDb_FinEmbedPf_FinEmbed_of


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
theorem _root_.solution : LateralTheory.DivDb.FinEmbed := by
  apply LateralTheory.DivDb.FinEmbedPf.FinEmbed_of
end LateralTheory.Fin.FinEmbed
