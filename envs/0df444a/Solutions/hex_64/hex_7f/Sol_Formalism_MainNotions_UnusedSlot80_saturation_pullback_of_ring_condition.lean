-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.saturation_pullback_of_ring_condition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:53:20.160103+00:00
-- url     : https://prove2.me/submissions/8015f2d5-214c-4b5b-9f58-fc8374f9e3a6

import Definitions.hex_10.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpsLetOfWin
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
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
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace Formalism.MainNotions.UnusedSlot80
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9 D HW F) : Formalism.MainNotions.ArcLiftingSetup.SaturationFrobeniusPullback D HW F := by
  intro l _ K LL hG _ _
  exact SatPW.satPCore_of ((HW l).W K 1 LL hG) Subtype.val_injective
    (fun T hT => h9 l K 1 LL hG T hT)
end Formalism.MainNotions.UnusedSlot80
