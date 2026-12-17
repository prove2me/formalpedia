-- Prove2me | solution 1 for AbelianDeRhamStructureFromPages.Adrs.abelianDeRhamStructure_of_page
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:08:32.204338+00:00
-- url     : https://prove2.me/submissions/063a43d2-6802-40c9-b8ea-17da14469eb0

import Mathlib
import Definitions.hex_cf.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineDeRhamAbelianStructureOfStatements
import Definitions.hex_db.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineSmoothLiftOfRelations
import Definitions.hex_3e.hex_19.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_AbelianHodgeDeRham_Bridge
import Definitions.hex_88.hex_5e.Def_Development_WeilBound_CoreStatements_AbelianDeRhamStructure_AbelianDeRhamPages_AbelianDeRhamStructureOfPage
import Theorems.hex_fb.hex_42.Thm_GlobalTheory_Published_abelianDeRhamStructure_crystallineDeRham_of_hypotheses
import Theorems.hex_aa.hex_5f.Thm_GlobalTheory_SmoothLift_crystallineSmoothLift_of_relations
import Theorems.hex_3a.hex_9f.Thm_P2M_FubiniStudyChowHeightFormula__Hdr_abelianHodgeDeRham_of_page_1c5f2167474d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AbelianDeRhamStructureFromPages AbelianDeRhamStructureFromPages.Adrs
namespace AbelianDeRhamStructureFromPages.Adrs
theorem _root_.solution (P : FubiniStudyChowHeightFormula₂.Hdr.AbelianDeRhamPage) : GlobalTheory.Published.AbelianDeRhamStructure :=
  (GlobalTheory.Published.abelianDeRhamStructure_crystallineDeRham_of_hypotheses GlobalTheory.SmoothLift.crystallineSmoothLift_of_relations
    (FubiniStudyChowHeightFormula₂.Hdr.abelianHodgeDeRham_of_page P)).1
end AbelianDeRhamStructureFromPages.Adrs
