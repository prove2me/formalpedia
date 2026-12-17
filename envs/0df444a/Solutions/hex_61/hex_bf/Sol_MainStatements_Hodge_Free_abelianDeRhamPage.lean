-- Prove2me | solution 1 for MainStatements.Hodge.Free.abelianDeRhamPage
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T18:48:20.653306+00:00
-- url     : https://prove2.me/submissions/b79430a1-9244-479b-8de3-c24ee8a8a676

import Mathlib
import Definitions.hex_b9.hex_a9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_AbelianDeRham_AbelianHodgeDeRham_AbelianHodgeDeRham
import Definitions.hex_da.hex_06.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_AbelianDeRham_AbelianHodgeDeRham_PageOf
import Definitions.hex_67.hex_f0.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_AbelianDeRham_AbelianHodgeDeRham_AbelianDeRhamPage
import Theorems.hex_20.hex_25.Thm_MainStatements_Hodge_Free_abelianHodgeDeRham
import Theorems.hex_7d.hex_8a.Thm_MainStatements_Hodge_Free_page_of_hodge


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MainStatements MainStatements.Hodge MainStatements.Hodge.Free
namespace MainStatements.Hodge.Free
theorem _root_.solution : FubiniStudyChowHeightFormula₂.Hdr.AbelianDeRhamPage := page_of_hodge abelianHodgeDeRham
end MainStatements.Hodge.Free
