-- Prove2me | solution 1 for GlobalTheory.IsSiegel.exists_riemannTheta_multiplier
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T00:15:20.461634+00:00
-- url     : https://prove2.me/submissions/0e85fd58-7cc0-4534-97d2-30138271fca8

import Mathlib
import Definitions.hex_a6.hex_03.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsEqTransposeMulDiagonalMul
import Definitions.hex_a1.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRepresentativesQuotientRangeMulVecLin
import Definitions.hex_ea.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_HasSumLocallyUniformlyOnIteratedFDerivRiemannThe
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_2b.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_GenMain
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_65.hex_f9.Def_ReciprocityTheory_SemistableReduction_ShareDetA
import Definitions.hex_2c.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FromBlocksMapIntCastMemSymplecticGroup
import Theorems.hex_76.hex_65.Thm_GlobalTheory_fromBlocks_map_intCast_mem_symplecticGroup
import Theorems.hex_97.hex_1b.Thm_GlobalTheory_isUnit_det_map_intCast
import Theorems.hex_f6.hex_90.Thm_GlobalTheory_IsSiegel_neg_inv_add_inv_mul
import Theorems.hex_aa.hex_1e.Thm_GlobalTheory_symplectic_action_eq
import Theorems.hex_d6.hex_77.Thm_GlobalTheory_IsSiegel_riemannTheta_symplectic
import Theorems.hex_4c.hex_d1.Thm_GlobalTheory_IsSiegel_isUnit_det
import Theorems.hex_98.hex_24.Thm_GlobalTheory_IsSiegel_neg_inv
import Theorems.hex_20.hex_d2.Thm_GlobalTheory_IsSiegel_siegelGaussIntegral_ne_zero
import Theorems.hex_c0.hex_2c.Thm_GlobalTheory_IsSiegel_siegelGaussIntegral_sq_mul_det
import Theorems.hex_68.hex_75.Thm_GlobalTheory_exists_representatives_quotient_range_mulVecLin
import Theorems.hex_47.hex_52.Thm_GlobalTheory_lineDerivList_nil
import Theorems.hex_40.hex_19.Thm_GlobalTheory_lineDerivList_zero
import Theorems.hex_f0.hex_46.Thm_GlobalTheory_mem_siegelUpperCoords
import Theorems.hex_11.hex_ec.Thm_GlobalTheory_riemannThetaJointForm_apply
import Theorems.hex_40.hex_ea.Thm_GlobalTheory_sq_sum_exp_pair
import Theorems.hex_03.hex_c3.Thm_GlobalTheory_symm_coprime_of_mem_symplecticGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.lineDerivList_nil
attribute [local simp] GlobalTheory.lineDerivList_zero
attribute [local simp] GlobalTheory.mem_siegelUpperCoords
attribute [local simp] GlobalTheory.riemannThetaJointForm_apply



set_option autoImplicit false
open Complex Matrix
open scoped Real
noncomputable section
open GlobalTheory
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {a b c d : Matrix ι ι ℤ}
namespace GlobalTheory
namespace IsSiegel
theorem _root_.solution {τ : Matrix ι ι ℂ} (hτ : IsSiegel τ)
    (h : fromBlocks a b c d ∈ symplecticGroup ι ℤ) (hodd : Odd d.det)
    (hb : ∀ μ, Even (μ ⬝ᵥ (dᵀ * b) *ᵥ μ)) (hc : ∀ μ, Even (μ ⬝ᵥ (aᵀ * c) *ᵥ μ)) :
    ∃ l : ℂ, l ^ 2 = (ZMod.χ₄ (d.det : ZMod 4) : ℤ) *
      (c.map ((↑) : ℤ → ℂ) * τ + d.map ((↑) : ℤ → ℂ)).det ∧
      ∀ z : ι → ℂ, riemannTheta 0 0 ((a.map (↑) * τ + b.map (↑)) * (c.map (↑) * τ + d.map (↑))⁻¹)
          ((c.map (↑) * τ + d.map (↑))⁻¹ᵀ *ᵥ z) *
        cexp (-(π * I) * (z ⬝ᵥ ((c.map (↑) * τ + d.map (↑))⁻¹ * c.map (↑)) *ᵥ z)) =
        l * riemannTheta 0 0 τ z := by
  have hd : d.det ≠ 0 := by
    rintro h0
    simp [h0] at hodd
  obtain ⟨r, hr⟩ := exists_representatives_quotient_range_mulVecLin hd
  refine ⟨_, ?_, hτ.riemannTheta_symplectic h hd hb hc r hr⟩
  obtain ⟨hs, hco⟩ := symm_coprime_of_mem_symplecticGroup h
  have hN := hτ.neg_inv_add_inv_mul h hd
  have hNu : IsUnit (τ⁻¹ + (d.map ((↑) : ℤ → ℂ))⁻¹ * c.map ((↑) : ℤ → ℂ)).det := by
    have := hN.isUnit_det
    rw [det_neg] at this
    exact isUnit_of_mul_isUnit_right this
  have e1 := (symplectic_action_eq (fromBlocks_map_intCast_mem_symplecticGroup ℂ h)
    (isUnit_det_map_intCast ℂ hd) hτ.isUnit_det hNu).1
  rw [div_pow, mul_pow, sq_sum_exp_pair hodd hs hb hco r hr, e1, det_mul, det_mul, ← Int.cast_det]
  generalize τ⁻¹ + (d.map ((↑) : ℤ → ℂ))⁻¹ * c.map ((↑) : ℤ → ℂ) = N at hN hNu
  have hσ : IsSiegel N⁻¹ := by
    have e : (-N)⁻¹ = -N⁻¹ := inv_eq_right_inv (by rw [neg_mul_neg, mul_nonsing_inv _ hNu])
    simpa [e] using hN.neg_inv
  have h1 := hσ.siegelGaussIntegral_sq_mul_det
  have h2 := hτ.siegelGaussIntegral_sq_mul_det
  have h3 := det_nonsing_inv_mul_det _ hNu
  rw [det_smul] at h1 h2
  have h4 : (-I) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (by simp)
  rw [div_eq_iff (pow_ne_zero _ hτ.siegelGaussIntegral_ne_zero)]
  apply mul_left_cancel₀ h4
  linear_combination ((ZMod.χ₄ (d.det : ZMod 4) : ℤ) * (d.det : ℂ)) * (N.det * h1 - N.det * h2 -
    (-I) ^ Fintype.card ι * siegelGaussIntegral N⁻¹ ^ 2 * h3)
end IsSiegel
end GlobalTheory
