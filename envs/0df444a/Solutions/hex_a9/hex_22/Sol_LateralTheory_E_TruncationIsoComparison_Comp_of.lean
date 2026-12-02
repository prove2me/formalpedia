-- Prove2me | solution 1 for LateralTheory.E.TruncationIsoComparison.Comp_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:28:45.05793+00:00
-- url     : https://prove2.me/submissions/4dc1794d-91eb-484c-9ee4-548006a3878d

import Definitions.hex_4a.hex_da.Def_Development_EtaleCohomology_EtaleSheaves_UnderFAOf
import Definitions.hex_9a.hex_a5.Def_Development_EtaleCohomology_EtaleSheaves_FPColimPf
import Definitions.hex_4e.hex_4a.Def_Development_EtaleCohomology_EtaleSheaves_EtStagePf
import Definitions.hex_24.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_SHExistsPf
import Definitions.hex_3e.hex_36.Def_Development_EtaleCohomology_EtaleSheaves_ArchimedeanComparison
import Theorems.hex_0f.hex_35.Thm_LateralTheory_E_TruncationIsoComparison_IEComp_of
import Theorems.hex_1e.hex_f9.Thm_LateralTheory_E_IECompPf_IEComp_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace LateralTheory.E.TruncationIsoComparison
theorem _root_.solution : LateralTheory.E.SHExistsPf.Comp := @LateralTheory.E.TruncationIsoComparison.IEComp_of
end LateralTheory.E.TruncationIsoComparison
