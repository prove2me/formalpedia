-- Prove2me | solution 1 for LateralTheory.Fin.SStein.intersectionNumber_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:38:50.886134+00:00
-- url     : https://prove2.me/submissions/875913ff-b414-4d78-8857-3d52c9709a5c

import Definitions.hex_6f.hex_fb.Def_Development_EtaleCohomology_CyclotomicDiscriminants_SSteinTPf
import Definitions.hex_31.hex_6a.Def_Development_EtaleCohomology_CyclotomicDiscriminants_FinSStein
import Theorems.hex_b3.hex_e9.Thm_LateralTheory_Fin_SStein_stein_statement_holds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.SStein
namespace LateralTheory.Fin.SStein
theorem _root_.solution : UpperTheory.V.ZK.SStein := stein_statement_holds
end LateralTheory.Fin.SStein
