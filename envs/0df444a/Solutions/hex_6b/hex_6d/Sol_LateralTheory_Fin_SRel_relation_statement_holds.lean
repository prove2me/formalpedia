-- Prove2me | solution 1 for LateralTheory.Fin.SRel.relation_statement_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:27:32.968661+00:00
-- url     : https://prove2.me/submissions/21b23c44-4e67-4066-8f14-81440f597dfb

import Definitions.hex_35.hex_84.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SRelTPf
import Definitions.hex_90.hex_8a.Def_Development_EtaleCohomology_CyclotomicDiscriminants_FinSRel
import Theorems.hex_29.hex_fc.Thm_LateralTheory_Q_SRelT_SRel_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.SRel
namespace LateralTheory.Fin.SRel
theorem _root_.solution : UpperTheory.V.ZK.SRel := by
  apply LateralTheory.Q.SRelT.SRel_of
end LateralTheory.Fin.SRel
