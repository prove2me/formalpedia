-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.relay_general_case_of_admissible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:21:33.417576+00:00
-- url     : https://prove2.me/submissions/5a6e2ed2-0dc4-41db-83be-29890fbdaa51

import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_8f.hex_ef.Def_Formalism_SharpRestriction_LevelLetterCocycles_RelayGeneralCaseOfAdmissible
import Theorems.hex_a2.hex_d0.Thm_Formalism_MainNotions_UnusedSlot80_Relay2_relayCore_of
import Theorems.hex_33.hex_8d.Thm_Formalism_MainNotions_UnusedSlot80_SatPW_satPCore_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Classical
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace Formalism.MainNotions.UnusedSlot80
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (h : AdmRelayA D HW F) :
    RelayArcLifting D HW F := by
  obtain ⟨h5, h9, hH, hTr, hS, hF1, hF2⟩ := h
  intro l _ K LL hG h1 h2
  exact Relay2.relayCore_of ((HW l).W K 1 LL hG) Subtype.val_injective
    (fun x hx => ⟨⟨x, ((D.loc l).v_O LL x).1 hx⟩, rfl⟩) (h9 l K 1 LL hG) (h5 l K 1 LL hG)
    (hH l K 1 LL hG) (hTr l K 1 LL hG) (hS l K LL hG h1 h2)
    (SatPW.satPCore_of ((HW l).W K 1 LL hG) Subtype.val_injective (fun T hT => h9 l K 1 LL hG T hT))
    (hF1 l K LL hG h1 h2) (hF2 l K LL hG h1 h2)
end Formalism.MainNotions.UnusedSlot80
