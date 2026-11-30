-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocInChart_eval__C_mul_X_fst_of_homog_25accdb7f473
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:15:22.201532+00:00
-- url     : https://prove2.me/submissions/091c6f43-38ad-417f-bf59-eca0f42114d5

import Mathlib
import Definitions.hex_40.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpOverLocFiniteCut
import Definitions.hex_99.hex_04.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpModel
import Definitions.hex_6d.hex_fd.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PHomLocRingMem
import Definitions.hex_50.hex_b9.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpOverLocInChart
import Theorems.hex_5f.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpOverLocInChart_coeff_eval__C_mul_X_fst_39b680f3c55e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
noncomputable section
universe u
open GroundTheory.Heights₂.Heights.NumbersDVR.BlowUpOverLocInChart
variable {R : Type*} [CommRing R] {κ : Type*} [DecidableEq κ] {E : κ → Type*}
namespace GroundTheory.Heights₂.Heights.NumbersDVR.BlowUpOverLocInChart
theorem _root_.solution [Fintype κ] {B : Type*} [CommRing B] (f : R →+* B)
    (a : (Σ o, E o) → B) {p : MvPolynomial (Σ o, E o) R} {b : κ → ℕ}
    (hp : IsWeightedHomogeneous (blockWeight E) p b) :
    eval₂ (C.comp f) (fun v => C (a v) * X v.1) p =
      monomial (Finsupp.equivFunOnFinite.symm b) (eval₂ f a p) := by
  classical
  ext e
  rw [coeff_eval₂_C_mul_X_fst, coeff_monomial]
  by_cases he : (⇑e : κ → ℕ) = b
  · have : Finsupp.equivFunOnFinite.symm b = e := by
      rw [← he]
      exact Finsupp.equivFunOnFinite.symm_apply_apply e
    rw [if_pos this, he, hp.weightedHomogeneousComponent_same]
  · have : Finsupp.equivFunOnFinite.symm b ≠ e := fun h => he (by rw [← h]; simp)
    rw [if_neg this, hp.weightedHomogeneousComponent_ne _ he, eval₂_zero]
end GroundTheory.Heights₂.Heights.NumbersDVR.BlowUpOverLocInChart
