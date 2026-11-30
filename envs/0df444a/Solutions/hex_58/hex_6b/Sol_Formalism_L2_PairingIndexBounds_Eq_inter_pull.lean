-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.inter_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:54:40.187892+00:00
-- url     : https://prove2.me/submissions/77483066-91f3-47fc-9e51-4dd552f02451

import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_c3.hex_71.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SemiCharImg
import Theorems.hex_ff.hex_9e.Thm_Formalism_L2_PairingIndexBounds_Eq_semiChar_img
import Theorems.hex_66.hex_c8.Thm_Formalism_L2_PairingIndexBounds_Eq_fixed_img
import Theorems.hex_97.hex_13.Thm_Formalism_L2_PairingIndexBounds_Eq_reps_img
import Theorems.hex_00.hex_13.Thm_Formalism_L2_PairingIndexBounds_Eq_relIdx_img
import Theorems.hex_17.hex_b2.Thm_Formalism_L2_PairingIndexBounds_Eq_sumU_pull
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_ed.hex_2b.Thm_Formalism_L2_Th1_H_interReps
import Theorems.hex_92.hex_d3.Thm_Formalism_L2_Th1_H_repsExist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq
open Formalism.L2.Th1.H
variable {V : Type} [AddCommGroup V] [Module ℂ V] (H : Sesq V) (α : V → ℂ) (δ : V ≃ₗ[ℂ] V)
namespace Formalism.L2.PairingIndexBounds.Eq
theorem _root_.solution (hH : IsHerm H) (hI : IsIsom H H (δ : V →ₗ[ℂ] V)) (hα : ∀ x, α (δ x) = α x)
    (Λ₁ Λ₂ : AddSubgroup V) (hs : IsSemiChar H Λ₂ α) (hidx : relIdx Λ₁ Λ₂ ≠ 0) {F : V → ℂ}
    (hF : F ∈ fixedBy H α Λ₁) :
    pullInv δ (inter H α Λ₁ Λ₂ F) =
      inter H α (imgLat (δ : V →ₗ[ℂ] V) Λ₁) (imgLat (δ : V →ₗ[ℂ] V) Λ₂) (pullInv δ F) := by
  funext z
  obtain ⟨S, hS⟩ := (repsExist V Λ₁ Λ₂ hidx).1
  rw [interReps V H hH _ _ α (semiChar_img H α δ hI hα hs) _ (fixed_img H α δ hI hα hF) _ (reps_img δ hS) z,
    relIdx_img, ← sumU_pull H α δ hI hα]
  show inter H α Λ₁ Λ₂ F (δ.symm z) = _
  rw [interReps V H hH _ _ α hs _ hF _ hS]
  rfl
end Formalism.L2.PairingIndexBounds.Eq
