-- Prove2me | solution 1 for Formalism.MainNotions.ZetaZeroFreeRegion.G_eq_Gz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T06:15:43.324456+00:00
-- url     : https://prove2.me/submissions/19515a4a-468b-4520-a32d-becca6d0ac23

import Mathlib
import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_b5.hex_05.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LandauZeroFreeHalfPlane
import Definitions.hex_c1.hex_b5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_ZetaZeroFreeRegion
import Theorems.hex_36.hex_04.Thm_Formalism_MainNotions_GlobalTheoryTheory_G_eq_Gfun


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ZetaZeroFreeRegion
namespace Formalism.MainNotions.ZetaZeroFreeRegion
theorem _root_.solution (y : ℝ) : Formalism.MainNotions.GlobalTheoryTheory.G y = Formalism.Gz y := by
  rw [Formalism.MainNotions.GlobalTheoryTheory.G_eq_Gfun]
  unfold Formalism.BasicNotions.Gfun Formalism.Gz Formalism.Sz
  ring
end Formalism.MainNotions.ZetaZeroFreeRegion
