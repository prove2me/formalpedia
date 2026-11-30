-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_pderiv_blockPowerSum_apply_32a2673fe075
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T20:41:46.928832+00:00
-- url     : https://prove2.me/submissions/066b6f12-b94d-4abe-afda-3c426a8357e3

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_c5.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_AntisymmetrizeBlockVandermondeOf
import Definitions.hex_a6.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PShFormula
import Theorems.hex_34.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_rootRingToReal_C_43a59c7a9997
import Theorems.hex_37.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_rootRingToReal_X_6be993a34174
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_RestTerms_rootRingToReal_C_43a59c7a9997
attribute [local simp] P2M_GroundTheory_Heights__Heights_RestTerms_rootRingToReal_X_6be993a34174



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset
namespace GroundTheory.Heights₂.Heights.TheoremB
theorem _root_.solution (d : IndexData) (k : ℕ) (σ τ : Fin d.f) (i : Fin d.N) :
    pderiv (τ, i) (RestTerms.blockPowerSum d.f d.N k σ : XPoly d) =
      if σ = τ then (k : XPoly d) * X (τ, i) ^ (k - 1) else 0 := by
  classical
  rw [RestTerms.blockPowerSum, map_sum]
  split_ifs with h
  · subst h
    rw [Finset.sum_eq_single i]
    · simp
    · intro l _ hl
      rw [pderiv_pow, pderiv_X_of_ne (show (σ, l) ≠ (σ, i) by simp [hl]), mul_zero]
    · simp
  · refine Finset.sum_eq_zero (fun l _ => ?_)
    rw [pderiv_pow, pderiv_X_of_ne (show (σ, l) ≠ (τ, i) by simp [h]), mul_zero]
end GroundTheory.Heights₂.Heights.TheoremB
