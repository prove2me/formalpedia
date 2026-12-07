-- Prove2me | solution 2 for Formalism.MainNotions.Inhab.gainP_eq_gainP_viewX
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:16:43.928149+00:00
-- url     : https://prove2.me/submissions/3bfd2c38-abf3-404f-9868-2e3944eab52d

import Definitions.hex_21.hex_12.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesCore
import Definitions.hex_0f.hex_76.Def_Formalism_SharpRestriction_InertJacobiLevels_TieTTwValsOfMem
import Definitions.hex_33.hex_45.Def_Formalism_SharpRestriction_InertJacobiLevels_TiesView
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits
variable {D : D7} {L : SizeData₂ D} (X : G.Inst D L) (K : G.Consts) (a b : G.HH D → ℤ)
theorem solution (p j : ℕ) : G.gainP X K a b p j = GC.gainP (viewX X) K a b p j := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
