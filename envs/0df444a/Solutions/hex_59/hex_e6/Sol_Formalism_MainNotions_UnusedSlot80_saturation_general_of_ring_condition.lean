-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.saturation_general_of_ring_condition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:53:24.267313+00:00
-- url     : https://prove2.me/submissions/ca27a179-4463-450d-87bf-cc9a1ed1736a

import Mathlib
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition
import Theorems.hex_58.hex_da.Thm_Formalism_MainNotions_UnusedSlot80_SatW_satCore_of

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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace Formalism.MainNotions.UnusedSlot80
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (h9 : Formalism.MainNotions.DeltaInvariantLattices.P9 D HW F) : SaturationArcLifting D HW F := by
  intro l _ K LL hG _ _
  exact SatW.satCore_of _ (fun a b hab => Subtype.ext hab) (h9 l K 1 LL hG)
end Formalism.MainNotions.UnusedSlot80
