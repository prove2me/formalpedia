-- Prove2me | solution 1 for DualFramesAlt.EigenUniformiser.eigen_uniformiser_props
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T00:42:34.639822+00:00
-- url     : https://prove2.me/submissions/23e74ca2-0fd4-41cd-bd45-1aff85dbcd43

import Mathlib
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdOfCoeffSubstXPowNeZero
import Definitions.hex_cf.hex_f2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_EigenUniformiser
import Theorems.hex_92.hex_69.Thm_DualFramesAlt_EigenUniformiser_coeff_zero_eigen_uniformiser
import Theorems.hex_a3.hex_1c.Thm_DualFramesAlt_EigenUniformiser_coeff_one_eigen_uniformiser
import Theorems.hex_2d.hex_42.Thm_DualFramesAlt_EigenUniformiser_constantCoeff_eigen_uniformiser
import Theorems.hex_df.hex_ca.Thm_DualFramesAlt_EigenUniformiser_isUnit_coeff_one_eigen_uniformiser
import Theorems.hex_21.hex_e3.Thm_DualFramesAlt_EigenUniformiser_rho_eigen_uniformiser
import Theorems.hex_30.hex_69.Thm_DualFramesAlt_EigenUniformiser_subst_surjective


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
namespace DualFramesAlt.EigenUniformiser
theorem _root_.solution (D : Data O Δ) (hs : IsUnit (Fintype.card Δ : O)) :
    pi1 D hs - X ∈ (Ideal.span {X ^ 2} : Ideal (PowerSeries O)) ∧
    (∀ δ, D.ρ δ (pi1 D hs) = (D.ω δ : O) • pi1 D hs) ∧
    (∀ f : PowerSeries O, ∃ g : PowerSeries O, f = PowerSeries.subst (pi1 D hs) g) := by
  refine ⟨?_, rho_eigen_uniformiser D hs, subst_surjective (constantCoeff_eigen_uniformiser D hs) (isUnit_coeff_one_eigen_uniformiser D hs)⟩
  rw [Ideal.mem_span_singleton, X_pow_dvd_iff]
  intro m hm
  interval_cases m
  · rw [map_sub, coeff_zero_eigen_uniformiser, coeff_zero_X, sub_zero]
  · rw [map_sub, coeff_one_eigen_uniformiser, coeff_one_X, sub_self]
end DualFramesAlt.EigenUniformiser
