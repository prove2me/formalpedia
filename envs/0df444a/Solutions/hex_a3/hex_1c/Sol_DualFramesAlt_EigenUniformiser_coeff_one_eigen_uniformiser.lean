-- Prove2me | solution 1 for DualFramesAlt.EigenUniformiser.coeff_one_eigen_uniformiser
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:30:33.866202+00:00
-- url     : https://prove2.me/submissions/1d864c9c-568b-4003-9dad-030e5b563d53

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
theorem _root_.solution : coeff 1 (pi1 D hs) = 1 := by
  rw [coeff_eigen_uniformiser]
  have h1 : ∀ δ, coeff 1 (D.ρ δ X) = (D.ω δ : O) := by
    intro δ
    rw [D.hv, show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply,
      D.hv0]
  simp_rw [h1, Units.inv_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact hs.val_inv_mul
end DualFramesAlt.EigenUniformiser
