-- Prove2me | solution 1 for DualFramesAlt.EigenUniformiser.coeff_zero_eigen_uniformiser
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:30:49.848655+00:00
-- url     : https://prove2.me/submissions/1c7689a8-f00f-4719-9ea3-c7a47fec2b39

import Mathlib
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdOfCoeffSubstXPowNeZero
import Definitions.hex_cf.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenUniformiser
import Theorems.hex_07.hex_cb.Thm_DualFramesAlt_EigenUniformiser_coeff_eigen_uniformiser

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DualFramesAlt DualFramesAlt.EigenUniformiser
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] {Δ : Type*} [Group Δ] [Fintype Δ] [IsCyclic Δ]
variable (D : Data O Δ)
variable (hs : IsUnit (Fintype.card Δ : O))
namespace DualFramesAlt.EigenUniformiser
theorem _root_.solution : coeff 0 (pi1 D hs) = 0 := by
  rw [coeff_eigen_uniformiser]
  simp [D.hv]
end DualFramesAlt.EigenUniformiser
