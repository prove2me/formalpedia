-- Prove2me | solution 2 for Formalism.MainNotions.Inhab.duStarU_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:17:38.341257+00:00
-- url     : https://prove2.me/submissions/295a5ea0-4278-4409-ab2a-98715cb8b656

import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_61.hex_48.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraNum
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
open Formalism.BasicNotions Formalism.MainNotions.StandardLattice Finset
theorem solution (D : D7) (u : D.what₂.Word) : duStarU D u = duStarH D.host (D.hcW u) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
