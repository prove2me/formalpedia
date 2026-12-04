-- Prove2me | solution 1 for Formalism.MainNotions.muRank_items
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:43:35.197146+00:00
-- url     : https://prove2.me/submissions/0614680f-be99-4c03-8d65-946827e4f0d2

import Definitions.hex_cd.hex_4d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalLinkOfPartStatementsWithDelta
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_d3.hex_3e.Def_Formalism_SharpRestriction_GlobalSchurBounds_TotallyPositiveTraceGeOfNormDiscr
import Definitions.hex_d6.hex_1d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_UpperSlopeOfMaximalConstant
import Definitions.hex_0a.hex_8d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_IntegralityOfCommutation
import Definitions.hex_03.hex_e2.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_CongruenceNoKernelOfHeckeRamified
import Definitions.hex_5e.hex_a9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_FamilyPartFiveExplicitHolds
import Definitions.hex_09.hex_67.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_FamilyPartFiveOfExplicitConstants
import Definitions.hex_31.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_PlacesMin
import Definitions.hex_f8.hex_7d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkMin
import Theorems.hex_04.hex_73.Thm_Formalism_MainNotions_lvlF_of
import Theorems.hex_1f.hex_4d.Thm_Formalism_MainNotions_nuCommensF_min
import Theorems.hex_a5.hex_d2.Thm_Formalism_MainNotions_muRank_min
import Theorems.hex_84.hex_11.Thm_Formalism_MainNotions_Lnk_nuFullF_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions Formalism.MainNotions.Lnk Formalism.MainNotions.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory
variable {eps : ℝ}
namespace Formalism.MainNotions
theorem _root_.solution (Fm : FamP eps) (C0 : ℝ) (hC0 : 0 < C0) (hT2 : FamU Fm product_first_zeroth_parts.family_property_and) (hT5 : FamU Fm LocalLatticeBases.CongruenceLatticeLengthBound) :
    TuSize Fm → ChosenProviso Fm C0 → NuFullF Fm ∧ J.MuRank Fm := by
  intro hTu cPr
  have tSet : SettingEventually Fm := Formalism.L2.GlobalTheoryTheory.Places.settingF_of Fm hTu
  have hE : J.LvlF Fm := lvlF_of Fm tSet hT2 hT5
  have hNF : NuFullF Fm := nuFullF_of Fm (nuCommensF_min Fm hE)
  exact ⟨hNF, muRank_min Fm hC0 cPr hNF hE tSet⟩
end Formalism.MainNotions
