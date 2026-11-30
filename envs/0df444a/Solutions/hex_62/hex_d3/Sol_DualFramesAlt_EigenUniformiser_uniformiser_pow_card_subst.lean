-- Prove2me | solution 1 for DualFramesAlt.EigenUniformiser.uniformiser_pow_card_subst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:46:34.164887+00:00
-- url     : https://prove2.me/submissions/ea7a1af6-ab44-47de-9ca4-565442bbf1fd

import Mathlib
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdOfCoeffSubstXPowNeZero
import Definitions.hex_cf.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenUniformiser
import Theorems.hex_c9.hex_9b.Thm_DualFramesAlt_EigenUniformiser_card_ne_zero
import Theorems.hex_2d.hex_42.Thm_DualFramesAlt_EigenUniformiser_constantCoeff_eigen_uniformiser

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
theorem _root_.solution (g : PowerSeries O) :
    PowerSeries.subst (pi1 D hs) (PowerSeries.subst (X ^ Fintype.card Δ : PowerSeries O) g) =
      PowerSeries.subst (pi1 D hs ^ Fintype.card Δ) g := by
  have hp := HasSubst.of_constantCoeff_zero' (constantCoeff_eigen_uniformiser D hs)
  rw [subst_comp_subst_apply (HasSubst.X_pow (card_ne_zero (Δ := Δ))) hp, subst_pow hp,
    subst_X hp]
end DualFramesAlt.EigenUniformiser
