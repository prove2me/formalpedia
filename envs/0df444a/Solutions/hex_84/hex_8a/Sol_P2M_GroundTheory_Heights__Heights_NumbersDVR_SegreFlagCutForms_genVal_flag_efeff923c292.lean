-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutForms_genVal_flag_efeff923c292
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T00:06:18.636911+00:00
-- url     : https://prove2.me/submissions/ed77b87e-95d0-478f-98df-4db6ac1c9b76

import Mathlib
import Definitions.hex_ec.hex_ae.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagCutForms
import Definitions.hex_13.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutTools
import Definitions.hex_2a.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PFlagBundleSectionFormsTools
import Definitions.hex_0f.hex_0a.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutForms
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_ae.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagBundleSectionForms_chartPow_ne_zero_53c4f1e3f5a9
import Theorems.hex_d5.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_repr_flag_inv_2fc3e8f8923d
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GenericProjClosureDivisor
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagCutForms
open FlagBundleSectionForms (chartPow chartPow_ne_zero)
variable {Ω : Type} [Field Ω] {N : ℕ} {E : Type} [AddCommGroup E] [Module Ω E] {Φ : Type} [Field Φ] [Algebra Ω Φ]
namespace GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagCutForms
theorem _root_.solution (w w' e : Module.Basis (Fin N) Ω E) (hsame : ∀ i j : Fin N, i < j → w.repr (w' i) j = 0)
    (t : Fin N → Φ) (k : ℕ) (hk : k < N) (χ : Module.Dual Ω E)
    (hlow : ∀ j, j < (⟨k, hk⟩ : Fin N) → χ (w' j) = 0) (htop : χ (w' ⟨k, hk⟩) = 1) :
    genVal w (flagCoord w e t (k + 1)) χ = flagLineCoord w' w e t (k + 1) ⟨k, hk⟩ := by
  unfold genVal flagLineCoord
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : (j : ℕ) < k + 1
  · have hχ : χ (w j) = w'.repr (w j) ⟨k, hk⟩ := by
      conv_lhs => rw [← w'.sum_repr (w j)]
      rw [map_sum, Finset.sum_eq_single ⟨k, hk⟩]
      · rw [map_smul, htop, smul_eq_mul, mul_one]
      · intro m _ hm
        rcases lt_or_gt_of_ne hm with hlt | hgt
        · rw [map_smul, hlow m hlt, smul_zero]
        · have hjm : j < m := by
            rw [Fin.lt_def] at hgt ⊢
            simp only at hgt
            omega
          rw [repr_flag_inv w w' hsame j m hjm, zero_smul, map_zero]
      · simp
    rw [hχ]
  · have h0 : flagCoord w e t (k + 1) j = 0 := by
      unfold flagCoord
      rw [if_neg hj]
    rw [h0, zero_mul, zero_mul]
end GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagCutForms
