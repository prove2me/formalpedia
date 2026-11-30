-- Prove2me | solution 1 for PositivityTheory.RgUd.Prod.CSel.centralSub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:51:34.754616+00:00
-- url     : https://prove2.me/submissions/54c1b8e9-0652-4497-b0af-a628631f750b

import Definitions.hex_90.hex_2f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_CentralGenerators_CentralSubGen
import Definitions.hex_50.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_CentralSub
import Theorems.hex_ed.hex_79.Thm_PositivityTheory_RgUd_Prod_CS_centralSub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Prod PositivityTheory.RgUd.Prod.CSel
namespace PositivityTheory.RgUd.Prod.CSel
theorem _root_.solution (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] :
    CentralSub k := PositivityTheory.RgUd.Prod.CS.centralSub k
end PositivityTheory.RgUd.Prod.CSel
