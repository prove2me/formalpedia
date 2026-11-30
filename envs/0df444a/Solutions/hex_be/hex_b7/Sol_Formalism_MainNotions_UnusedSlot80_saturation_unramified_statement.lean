-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.saturation_unramified_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:16:46.828129+00:00
-- url     : https://prove2.me/submissions/8f598ef7-b804-4713-97cf-9e679e047f8f

import Mathlib
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition
import Theorems.hex_6f.hex_7b.Thm_Formalism_MainNotions_UnusedSlot80_saturation_unramified_of_ring_condition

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
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) : SaturationTheoremEtale D HW F := fun h => saturation_unramified_of_ring_condition D HW F h.2
end Formalism.MainNotions.UnusedSlot80
