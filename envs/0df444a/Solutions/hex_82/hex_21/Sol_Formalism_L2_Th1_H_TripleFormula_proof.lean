-- Prove2me | solution 1 for Formalism.L2.Th1.H.TripleFormula_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:31:14.204998+00:00
-- url     : https://prove2.me/submissions/93bce196-f136-4e40-87d4-7468894e1713

import Definitions.hex_86.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_GaussDegenerate
import Definitions.hex_0b.hex_f8.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharacterIdentityReformulated2
import Definitions.hex_ab.hex_0e.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_DifferentialRepresentation
import Theorems.hex_3c.hex_0c.Thm_Formalism_L2_Th1_H_CharacterSumTripleLemmas_card_mul_sum
import Theorems.hex_05.hex_99.Thm_Formalism_L2_Th1_H_CharacterSumTripleLemmas_char_sum
import Theorems.hex_c7.hex_69.Thm_Formalism_L2_Th1_H_CharacterSumTripleLemmas_int_of_selfDual
import Theorems.hex_d6.hex_cf.Thm_Formalism_L2_Th1_H_CharacterSumTripleLemmas_altE_add_right
import Theorems.hex_55.hex_aa.Thm_Formalism_L2_Th1_H_CharacterSumTripleLemmas_move_left
import Theorems.hex_90.hex_bc.Thm_Formalism_L2_Th1_H_CharacterSumTripleLemmas_psi_term
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_cd.hex_1d.Thm_Formalism_L2_Th1_E_OperatorUThetaLemmas_opU_const_mul
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_8e.hex_ae.Thm_Formalism_L2_Th1_F_ThreeTermRelation_step
import Theorems.hex_9c.hex_2c.Thm_Formalism_L2_Th1_H_Inv_inter_smul
import Theorems.hex_b6.hex_20.Thm_Formalism_L2_Th1_H_Inv_opU_const_mul
import Theorems.hex_26.hex_88.Thm_Formalism_L2_Th1_H_Inv_opU_finset_sum
import Theorems.hex_de.hex_ad.Thm_Formalism_L2_Th1_H_indexEq
import Theorems.hex_85.hex_29.Thm_Formalism_L2_Th1_H_interClass
import Theorems.hex_c8.hex_ce.Thm_Formalism_L2_Th1_H_interFixed
import Theorems.hex_07.hex_04.Thm_Formalism_L2_Th1_H_interInv
import Theorems.hex_ed.hex_2b.Thm_Formalism_L2_Th1_H_interReps
import Theorems.hex_92.hex_d3.Thm_Formalism_L2_Th1_H_repsExist
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.H
open Formalism.L2.Th1.H.Inv Formalism.L2.Th1.H.CharacterSumTripleLemmas
namespace Formalism.L2.Th1.H
theorem _root_.solution : TripleFormula := by
  classical
  intro V _ _ H α Λ₁ Λ₂ Λ₃ hd S₂ S₃ hS₂ hS₃ F hF v
  have hH := hd.herm
  have hF2 : inter H α Λ₁ Λ₂ F ∈ fixedBy H α Λ₂ := interFixed V H hH Λ₁ Λ₂ α hd.sc₂ hd.i₁₂ F hF
  have hG3 : inter H α Λ₂ Λ₃ (inter H α Λ₁ Λ₂ F) ∈ fixedBy H α Λ₃ :=
    interFixed V H hH Λ₂ Λ₃ α hd.sc₃ hd.i₂₃ _ hF2
  set G := inter H α Λ₂ Λ₃ (inter H α Λ₁ Λ₂ F) with hGdef
  set c₁₂ : ℂ := ((Real.sqrt (relIdx Λ₁ Λ₂) : ℝ) : ℂ)⁻¹ with hc₁₂
  set c₂₃ : ℂ := ((Real.sqrt (relIdx Λ₂ Λ₃) : ℝ) : ℂ)⁻¹ with hc₂₃
  have hG : ∀ w, G w = c₂₃ * c₁₂ * ∑ z ∈ S₃, ∑ y ∈ S₂, α z * α y * opU H z (opU H y F) w := by
    intro w
    rw [hGdef, interReps V H hH Λ₂ Λ₃ α hd.sc₃ _ hF2 S₃ hS₃ w]
    have e : inter H α Λ₁ Λ₂ F = fun u => c₁₂ * sumU H α S₂ F u :=
      funext (interReps V H hH Λ₁ Λ₂ α hd.sc₂ F hF S₂ hS₂)
    rw [e]
    simp only [sumU, opU_const_mul, opU_finset_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
    ring
  have hGf : G = fun w => c₂₃ * c₁₂ * ∑ z ∈ S₃, ∑ y ∈ S₂, α z * α y * opU H z (opU H y F) w :=
    funext hG

  have hn : relIdx (Λ₂ ⊓ Λ₃) Λ₁ ≠ 0 := AddSubgroup.relIndex_inf_ne_zero hd.i₂₁ hd.i₃₁
  obtain ⟨⟨R, hR⟩, hcardR⟩ := repsExist V (Λ₂ ⊓ Λ₃) Λ₁ hn
  obtain ⟨⟨S₁, hS₁⟩, hcard₁⟩ := repsExist V Λ₃ Λ₁ hd.i₃₁
  have key : ∀ w, inter H α Λ₃ Λ₁ G w = tripleMu H α Λ₁ Λ₂ Λ₃ S₂ S₃ * F w := by
    intro w
    have step : ∀ x ∈ R, α x * opU H x G w = c₂₃ * c₁₂ * ∑ z ∈ S₃, ∑ y ∈ S₂,
        α z * α y * opU H z (opU H y F) w
          * Complex.exp (-(2 * (Real.pi : ℂ)) * Complex.I * (altE H x (z + y) : ℂ)) := by
      intro x hx
      have hxF : ∀ u, α x * opU H x F u = F u := hF x (hR.1 x hx)
      rw [hGf, opU_const_mul]
      simp only [opU_finset_sum, opU_const_mul]
      rw [← mul_assoc, mul_comm (α x) (c₂₃ * c₁₂), mul_assoc]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      linear_combination (α z * α y) * move_left hH α F x z y hxF w
    have hA : ∑ x ∈ R, α x * opU H x G w
        = (R.card : ℂ) * (c₂₃ * c₁₂ * tripleSum H α Λ₁ S₂ S₃ * F w) := by
      rw [Finset.sum_congr rfl step]
      calc ∑ x ∈ R, c₂₃ * c₁₂ * ∑ z ∈ S₃, ∑ y ∈ S₂, α z * α y * opU H z (opU H y F) w
              * Complex.exp (-(2 * (Real.pi : ℂ)) * Complex.I * (altE H x (z + y) : ℂ))
          = c₂₃ * c₁₂ * ∑ z ∈ S₃, ∑ y ∈ S₂, α z * α y * opU H z (opU H y F) w
              * ∑ x ∈ R, Complex.exp (-(2 * (Real.pi : ℂ)) * Complex.I * (altE H x (z + y) : ℂ)) := by
            rw [← Finset.mul_sum]
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.mul_sum]
        _ = c₂₃ * c₁₂ * ∑ z ∈ S₃, ∑ y ∈ S₂,
              (if z + y ∈ Λ₁ then (R.card : ℂ) * (psiT H α z y * F w) else 0) := by
            congr 1
            refine Finset.sum_congr rfl fun z hz => Finset.sum_congr rfl fun y hy => ?_
            have hz3 : z ∈ Λ₃ := hS₃.1 z hz
            have hy2 : y ∈ Λ₂ := hS₂.1 y hy
            have hv : ∀ t ∈ Λ₁, t ∈ Λ₂ ⊓ Λ₃ → ∃ m : ℤ, altE H t (z + y) = (m : ℝ) := by
              intro t _ ht
              obtain ⟨m₁, hm₁⟩ := int_of_selfDual hd.sd₃ (AddSubgroup.mem_inf.1 ht).2 hz3
              obtain ⟨m₂, hm₂⟩ := int_of_selfDual hd.sd₂ (AddSubgroup.mem_inf.1 ht).1 hy2
              exact ⟨m₁ + m₂, by rw [altE_add_right, hm₁, hm₂]; push_cast; ring⟩
            rw [char_sum hH hd.sd₁ hR hv]
            split_ifs with h
            · rw [← psi_term hH hd.sc₁ hF h w]; ring
            · ring
        _ = (R.card : ℂ) * (c₂₃ * c₁₂ * tripleSum H α Λ₁ S₂ S₃ * F w) := by
            simp only [tripleSum, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
            split_ifs <;> ring
    have hB := card_mul_sum hR hS₁ (inf_le_right : Λ₂ ⊓ Λ₃ ≤ Λ₃) (fun x => α x * opU H x G w)
      (fun x hx t ht htM => interClass V H hH Λ₃ Λ₁ α hd.sc₁ G hG3 x hx t ht htM w)
    rw [hA] at hB
    have hR0 : (R.card : ℂ) ≠ 0 := by rw [hcardR R hR]; exact_mod_cast hn
    have hS1sum : ∑ x ∈ S₁, α x * opU H x G w
        = (S₁.card : ℂ) * (c₂₃ * c₁₂ * tripleSum H α Λ₁ S₂ S₃ * F w) := by
      apply mul_left_cancel₀ hR0
      linear_combination -hB
    rw [interReps V H hH Λ₃ Λ₁ α hd.sc₁ G hG3 S₁ hS₁ w]
    simp only [sumU]
    rw [hS1sum, hcard₁ S₁ hS₁, ← indexEq V H hH Λ₁ Λ₃ hd.sd₁ hd.sd₃ hd.i₁₃ hd.i₃₁]
    simp only [tripleMu, hc₁₂, hc₂₃]
    have ha : ((Real.sqrt (relIdx Λ₁ Λ₃) : ℝ) : ℂ) * ((Real.sqrt (relIdx Λ₁ Λ₃) : ℝ) : ℂ)
        = ((relIdx Λ₁ Λ₃ : ℕ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]; simp
    have ha0 : ((Real.sqrt (relIdx Λ₁ Λ₃) : ℝ) : ℂ) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at ha
      exact hd.i₁₃ (by exact_mod_cast ha.symm)
    rw [← ha]
    push_cast
    field_simp
  have hinv := interInv V H hH Λ₃ Λ₁ α hd.sd₃ hd.sd₁ hd.sc₃ hd.sc₁ hd.i₃₁ hd.i₁₃ G hG3 v
  have hI : inter H α Λ₃ Λ₁ G = tripleMu H α Λ₁ Λ₂ Λ₃ S₂ S₃ • F := funext fun w => by
    rw [key w]; rfl
  rw [← hinv, hI, inter_smul]
  rfl
end Formalism.L2.Th1.H
