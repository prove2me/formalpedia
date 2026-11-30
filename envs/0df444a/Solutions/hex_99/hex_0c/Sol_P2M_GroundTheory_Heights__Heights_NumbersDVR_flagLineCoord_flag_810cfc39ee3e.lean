-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_flagLineCoord_flag_810cfc39ee3e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T23:26:21.257701+00:00
-- url     : https://prove2.me/submissions/4f72f065-7ee7-493f-b2b1-7cffebd4e922

import Mathlib
import Definitions.hex_fd.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsSegreFlagCut
import Definitions.hex_60.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDivisor
import Definitions.hex_34.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairCocycle
import Definitions.hex_48.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumSectionCut
import Definitions.hex_13.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutTools
import Theorems.hex_d5.hex_0a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_repr_flag_inv_2fc3e8f8923d
import Theorems.hex_36.hex_52.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_repr_flag_diag_014c617ae8cc
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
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
open MvPolynomial GenericProjClosureDivisor
noncomputable section
variable {Ω : Type*} [Field Ω] {N : ℕ} {E : Type*} [AddCommGroup E] [Module Ω E] {Φ : Type*} [Field Φ]
  [Algebra Ω Φ]
namespace GroundTheory.Heights₂.Heights.NumbersDVR
theorem _root_.solution (w w' e : Module.Basis (Fin N) Ω E)
    (hsame : ∀ i j : Fin N, i < j → w.repr (w' i) j = 0) (t : Fin N → Φ) (k : ℕ) (hk : k < N) :
    flagLineCoord w w e t (k + 1) ⟨k, hk⟩ =
      algebraMap Ω Φ (w.repr (w' ⟨k, hk⟩) ⟨k, hk⟩) * flagLineCoord w' w e t (k + 1) ⟨k, hk⟩ := by
  classical
  unfold flagLineCoord
  rw [Finset.sum_eq_single ⟨k, hk⟩, Finset.sum_eq_single ⟨k, hk⟩]
  · rw [Module.Basis.repr_self, Finsupp.single_eq_same, map_one, mul_one, ← mul_assoc,
      mul_comm (algebraMap Ω Φ _), mul_assoc, ← map_mul, repr_flag_diag w w' hsame, map_one, mul_one]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · rw [repr_flag_inv w w' hsame j ⟨k, hk⟩ hlt, map_zero, mul_zero]
    · have h0 : flagCoord w e t (k + 1) j = 0 := by
        unfold flagCoord
        rw [if_neg]
        exact fun h => absurd hgt (by rw [Fin.lt_def]; simp only; omega)
      rw [h0, zero_mul]
  · simp
  · intro j _ hj
    rw [Module.Basis.repr_self, Finsupp.single_apply, if_neg hj, map_zero, mul_zero]
  · simp
end GroundTheory.Heights₂.Heights.NumbersDVR
