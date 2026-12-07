-- Prove2me | solution 2 for Formalism.MainNotions.WachCoordinates.parM_eq_Mpar
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:58:39.505604+00:00
-- url     : https://prove2.me/submissions/fb041939-aa84-43cc-bacf-b182191680e1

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
theorem solution (l g h : ℕ) : Formalism.ExponentWindows.E.parM l h g = Mpar l g h := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
