-- Prove2me | solution 1 for PositivityTheory.HtPt.Siua.siu_kodaira
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T23:32:39.851206+00:00
-- url     : https://prove2.me/submissions/da9dfac8-5cc5-4c8e-b5b9-d89e5f142523

import Definitions.hex_ed.hex_b2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_SiuaKodOf
import Definitions.hex_03.hex_2b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_SiuSegre
import Definitions.hex_87.hex_af.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_SiuKodaira
import Theorems.hex_1f.hex_3b.Thm_PositivityTheory_HtPt_Siua_siu_kodaira_of
import Theorems.hex_ad.hex_f3.Thm_PositivityTheory_HtPt_Siub_siu_segre


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Siua
namespace PositivityTheory.HtPt.Siua
theorem _root_.solution : VeryAmpleNefPlusAmple.Statement → SectionCount.Statement →
    GroundTheory.Heights₂.Heights.HilbertSamuel.KodairaGeneric.Statement :=
  siu_kodaira_of PositivityTheory.HtPt.Siub.siu_segre
end PositivityTheory.HtPt.Siua
