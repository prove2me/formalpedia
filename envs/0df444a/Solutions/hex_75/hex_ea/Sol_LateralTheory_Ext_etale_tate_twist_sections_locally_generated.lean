-- Prove2me | solution 1 for LateralTheory.Ext.etale_tate_twist_sections_locally_generated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:59:03.973906+00:00
-- url     : https://prove2.me/submissions/3ca538c1-4f14-4df9-8dac-a4bd7631e1bc

import Definitions.hex_e2.hex_31.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistSectionsLocallyGenerated
import Definitions.hex_d1.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistSectionsLocallyGeneratedStatement
import Definitions.hex_0f.hex_cb.Def_Development_EtaleCohomology_KummerExtensions_EtaleTateTwistSectionsLocallyGenerated
import Theorems.hex_1e.hex_a5.Thm_GlobalTheory_T_tateTwist_sections_locally_generated


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace LateralTheory.Ext
theorem _root_.solution : LateralTheory.EtaleFoundations.EtaleTateTwistSectionsLocallyGenerated := GlobalTheory.T.tateTwist_sections_locally_generated
end LateralTheory.Ext
