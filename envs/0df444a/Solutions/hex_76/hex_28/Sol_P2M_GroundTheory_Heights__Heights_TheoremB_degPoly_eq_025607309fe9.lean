-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TheoremB_degPoly_eq_025607309fe9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T21:23:25.252152+00:00
-- url     : https://prove2.me/submissions/d18a1e5f-185e-4bca-9266-11fd06a5f0b3

import Mathlib
import Definitions.hex_ae.hex_61.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_Statements
import Definitions.hex_e6.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_RemainderTerms_PFlagVandermondeHomogeneous
import Definitions.hex_48.hex_73.Def_GroundTheory_HeightsAndTheta_Heights_MultinomialWeights_PCFlPos
import Theorems.hex_ae.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_coeff_polarPoly_a24ea255ae0c
import Theorems.hex_8f.hex_1c.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_coeff_neg_outerDot_pow_f8f70f9c2bad
import Theorems.hex_a4.hex_00.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_flagIntegral_monomial_f668a30348a0
import Theorems.hex_78.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_TheoremB_prod_factorial_mul_multinomial_bf30eedd17c6
import Theorems.hex_be.hex_42.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_FlagVandermondeHomogeneous_proof_4d4b970bab40
import Theorems.hex_e3.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_RestTerms_VandermondeOfHomogeneous_proof_eb784eab83eb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.TheoremB
open MvPolynomial Finset
namespace GroundTheory.Heights₂.Heights.TheoremB
theorem _root_.solution (d : IndexData) :
    degPoly d = C (((d.D).factorial : ℚ) / (∏ i : Fin d.N, ((i : ℕ).factorial : ℚ)) ^ d.f) *
      RestTerms.blockVandermonde d.f d.N := by
  ext m
  rw [coeff_C_mul, degPoly, coeff_polarPoly, coeff_neg_outerDot_pow]
  split_ifs with h
  · rw [← mul_one ((-1) ^ d.D * (m.multinomial : ℚ)), ← smul_eq_mul, ← smul_monomial,
      map_smul, intFl, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    change _ * (flagNormalisation d.f d.N * RestTerms.flagIntegral d.f d.N (monomial m 1)) = _
    rw [flagIntegral_monomial, flagNormalisation]
    have hf := prod_factorial_mul_multinomial m
    rw [h] at hf
    have hD : d.D = RestTerms.topDegree d.f d.N := rfl
    rw [← hf, ← hD]
    have hP : (∏ i : Fin d.N, ((i : ℕ).factorial : ℚ)) ^ d.f ≠ 0 := by positivity
    field_simp
    have h1 : ((-1 : ℚ) ^ d.D) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [h1, one_mul]
  · rw [map_zero]
    have hom := RestTerms.FlagVandermondeHomogeneous.proof d.f d.N
    rw [hom.coeff_eq_zero, mul_zero]
    intro hdeg
    apply h
    change _ = RestTerms.topDegree _ _
    rw [← hdeg]
    rfl
end GroundTheory.Heights₂.Heights.TheoremB
