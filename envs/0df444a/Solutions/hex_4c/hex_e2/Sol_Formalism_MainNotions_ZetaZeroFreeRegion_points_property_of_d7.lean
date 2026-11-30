-- Prove2me | solution 1 for Formalism.MainNotions.ZetaZeroFreeRegion.points_property_of_d7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:14:49.58305+00:00
-- url     : https://prove2.me/submissions/907d3666-009f-4280-aa22-d8ab95ed9e37

import Mathlib
import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_b5.hex_05.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_LandauZeroFreeHalfPlane
import Definitions.hex_c1.hex_b5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_ZetaZeroFreeRegion
import Theorems.hex_77.hex_ab.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_G_eq_Gz
import Theorems.hex_f1.hex_f4.Thm_Formalism_MainNotions_ZetaZeroFreeRegion_SlopeTestRemainingChoices_landau_zero_free_half_plane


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
theorem _root_.solution : PointsLemma := by
  intro θ y0 h0 h1 hG s hs
  exact SlopeTestRemainingChoices.landau_zero_free_half_plane θ h0 h1 y0 (fun y hy => (G_eq_Gz y) ▸ hG y hy) s hs
end Formalism.MainNotions.ZetaZeroFreeRegion
