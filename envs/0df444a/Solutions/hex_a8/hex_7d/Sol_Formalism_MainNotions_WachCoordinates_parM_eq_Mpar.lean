-- Prove2me | solution 1 for Formalism.MainNotions.WachCoordinates.parM_eq_Mpar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T09:51:05.231288+00:00
-- url     : https://prove2.me/submissions/5e831f12-9fc7-4453-96f0-cb6291739f7c

import Definitions.hex_f1.hex_81.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachCoordinates
import Definitions.hex_a3.hex_45.Def_Formalism_DistinguishedUnitIdeals_FinalArcProps
import Definitions.hex_a4.hex_11.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExponentWindowSubsetShort

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.WachCoordinates
open Formalism.ExponentWindows (Kind)
namespace Formalism.MainNotions.WachCoordinates
theorem _root_.solution (l g h : ℕ) : Formalism.ExponentWindows.E.parM l h g = Mpar l g h := rfl
end Formalism.MainNotions.WachCoordinates
