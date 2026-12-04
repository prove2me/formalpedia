-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.toolsAlg_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:21:34.163562+00:00
-- url     : https://prove2.me/submissions/01aabd17-122a-449f-a5f8-3786adb655ae

import Definitions.hex_4c.hex_34.Def_Formalism_SharpRestriction_LevelLetterCocycles_ReductionZeroOfPrincipalUnit
import Definitions.hex_e1.hex_a5.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsDvdPowOfNotIsUnitDvr
import Definitions.hex_c1.hex_c7.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneralOfLevelInverse
import Definitions.hex_17.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_KillWinLOf
import Definitions.hex_5e.hex_27.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneralStatementHolds
import Theorems.hex_c7.hex_1a.Thm_Formalism_MainNotions_N_Br_PD_p
import Theorems.hex_4f.hex_ca.Thm_Formalism_MainNotions_N_Pv_LocalLengthBound_p_ne_zero_O
import Theorems.hex_3a.hex_32.Thm_Formalism_MainNotions_UnusedSlot80_ToolsR_tools1
import Theorems.hex_1d.hex_3e.Thm_Formalism_MainNotions_UnusedSlot80_ToolsR_tools2
import Theorems.hex_1d.hex_6a.Thm_Formalism_MainNotions_UnusedSlot80_ToolsR_tools3
import Theorems.hex_20.hex_a9.Thm_Formalism_MainNotions_UnusedSlot80_ToolsR_tools4
import Theorems.hex_70.hex_5d.Thm_Formalism_MainNotions_UnusedSlot80_ring_condition_uniformizer_polynomial
import Theorems.hex_11.hex_d1.Thm_Formalism_MainNotions_WachCoordinates_Br_complete_OL
import Theorems.hex_f6.hex_4c.Thm_Formalism_MainNotions_WachCoordinates_Br_not_isUnit_p
import Theorems.hex_07.hex_ba.Thm_Formalism_MainNotions_WachCoordinates_Br_p_ne_zero_O
import Theorems.hex_91.hex_3f.Thm_Formalism_MainNotions_WachCoordinates_Br_valRing_rec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup
namespace Formalism.MainNotions.UnusedSlot80
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9 D HW F)
    (l : ℕ) [Fact l.Prime] (K LL : FinExt l) (h : CaseA K LL) :
    Formalism.MainNotions.WachCoordinates.ToolsAlg ((HW l).W K 1 LL h.2.2) := by
  have hR : ToolsR.RingP ((HW l).W K 1 LL h.2.2) := ring_condition_uniformizer_polynomial D HW F h9 l K LL h
  have : FiniteDimensional ℚ_[l] ↥(K0 K) := ((D.loc l).PD K).finK₀
  have : NeZero (Module.finrank ℚ_[l] ↥(K0 K)) := ⟨Module.finrank_pos.ne'⟩
  have hp0 := Formalism.MainNotions.WachCoordinates.Br.p_ne_zero_O ((HW l).W K 1 LL h.2.2)
  have hpu := Formalism.MainNotions.WachCoordinates.Br.not_isUnit_p ((HW l).W K 1 LL h.2.2) (Formalism.MainNotions.WachCoordinates.Br.valRing_rec (D.loc l) LL)
  have : IsAdicComplete (Ideal.span {((((D.loc l).PD K).p : ℕ) : ↥(OL LL))}) ↥(OL LL) := by
    rw [(D.loc l).PD_p]
    exact Formalism.MainNotions.WachCoordinates.Br.complete_OL LL
  exact ⟨ToolsR.tools1 hR, ToolsR.tools2 hR hp0 hpu, ToolsR.tools3 hR, ToolsR.tools4 hR⟩
end Formalism.MainNotions.UnusedSlot80
