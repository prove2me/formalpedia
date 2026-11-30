-- Prove2me | solution 1 for Formalism.MainNotions.PlaneGram.stmtEF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:40:58.402629+00:00
-- url     : https://prove2.me/submissions/302aeac6-9464-45ea-8c27-601a71bd9e57

import Definitions.hex_db.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_PlaneGramTheoremOfLemmas
import Definitions.hex_02.hex_7d.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrData
import Definitions.hex_86.hex_6a.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_SecondValuationOfAdmitted
import Definitions.hex_41.hex_de.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrRenExpandMonomial
import Definitions.hex_76.hex_ae.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_UnitLevelOne
import Definitions.hex_75.hex_da.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrSpan
import Definitions.hex_b6.hex_54.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments
import Theorems.hex_1c.hex_c1.Thm_Formalism_MainNotions_PlaneGram_stmt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
open Formalism.MainNotions.G
namespace Formalism.MainNotions.PlaneGram
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) : Formalism.MainNotions.PlaneGramData.FamilyClosedForm Fm :=
  ⟨26, 2, 24, 60, by norm_num, by norm_num, by norm_num, by norm_num, 0, fun _ hCH _ _ _ => stmt _ hCH⟩
end Formalism.MainNotions.PlaneGram
