-- Prove2me | solution 1 for Formalism.HermitianLattices.StabilizerLevels.PfB.principalRiemann
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:32:22.434761+00:00
-- url     : https://prove2.me/submissions/50bb5c4f-5252-4bc9-9c92-8061f360d439

import Mathlib
import Definitions.hex_99.hex_3a.Def_Formalism_GL3MeanSquares_CongruenceTorsion
import Definitions.hex_9a.hex_ee.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DifferenceStableUnderAction
import Definitions.hex_d3.hex_61.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DifferentIdealConditions
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_93.hex_66.Def_Formalism_TameInertiaTowers_TowerFieldFoundations
import Definitions.hex_b1.hex_4f.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_CongruenceSubgroupTorsionFree
import Theorems.hex_0f.hex_3c.Thm_Formalism_HermitianLattices_StabilizerLevels_PfB_fi_neg_mem
import Theorems.hex_46.hex_dc.Thm_Formalism_HermitianLattices_StabilizerLevels_PfB_mem_div_smul
import Theorems.hex_00.hex_3d.Thm_Formalism_HermitianLattices_StabilizerLevels_PfB_conjNorm
import Theorems.hex_81.hex_4c.Thm_Formalism_HermitianLattices_StabilizerLevels_PfB_algG
import Theorems.hex_ea.hex_9a.Thm_Formalism_HermitianLattices_StabilizerLevels_PfB_signs
import Theorems.hex_2a.hex_f0.Thm_Formalism_FrobeniusOrbits_DiscrB_bE_sq
import Theorems.hex_1b.hex_2b.Thm_Formalism_FrobeniusOrbits_HostHyp_toHypOdd
import Theorems.hex_dc.hex_e4.Thm_Formalism_FrobeniusOrbits_Principal_bE_mem_KinE
import Theorems.hex_75.hex_68.Thm_Formalism_FrobeniusOrbits_SplitK_finrank_K
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_45.hex_ba.Thm_Formalism_FrobeniusOrbits_hostGalSpec
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_79.hex_75.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_difference_absolute_bound
import Theorems.hex_69.hex_3c.Thm_Formalism_TwoAdicCyclotomicDecomposition_HypQD_toHypOdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.StabilizerLevels
open Formalism.HermitianLattices.StabilizerLevels.PfB
open NumberField IntermediateField Ideal IsDedekindDomain nonZeroDivisors
open scoped Pointwise
open Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition Formalism.HermitianLattices.FiltrationBoundaryCriterion
namespace Formalism.HermitianLattices.StabilizerLevels.PfB
theorem _root_.solution : PrincipalRiemann := by
  intro e q d hH L _ _ ζ a b h σ hσ 𝔟 h𝔟 𝔠 h𝔠 ξ hξ
  obtain ⟨s1, s2⟩ := signs e q d hH L ζ a b h σ hσ (Ideal.absNorm 𝔠) ξ hξ
  refine ⟨s1, s2, ?_⟩
  intro x
  have hsq : bE ζ a b ^ 2 = -(d : hostE ζ a b) := DiscrB.bE_sq h
  have hNb0 : ((Ideal.absNorm 𝔠 : ℕ) : hostE ζ a b) * bE ζ a b ≠ 0 := by
    intro h0; rw [h0] at hξ; simp at hξ
  have hb0 : bE ζ a b ≠ 0 := right_ne_zero_of_mul hNb0
  have hN0 : ((Ideal.absNorm 𝔠 : ℕ) : hostE ζ a b) ≠ 0 := left_ne_zero_of_mul hNb0
  have hσb : σ (bE ζ a b) = - bE ζ a b := by
    have := (hostGalSpec e q d hH.toHypOdd L ζ a b h σ).2.1
    rw [hσ] at this
    apply Subtype.ext
    rw [this]
    simp [cc, c0, bE]
  have hK : Module.finrank ℚ (KinE ζ a b) = 2 :=
    Formalism.FrobeniusOrbits.SplitK.finrank_K (L := hostE ζ a b) (b := bE ζ a b) hH.2.1.pos hsq
  have hCC := conjNorm (KinE ζ a b) hK σ ⟨bE ζ a b, Principal.bE_mem_KinE ζ a b⟩
    (by
      show σ (bE ζ a b) ≠ bE ζ a b
      rw [hσb]
      intro h1
      apply hb0
      linear_combination (-1 / 2 : hostE ζ a b) * h1) 𝔠 h𝔠
  obtain ⟨β, hβ, hdiff⟩ := difference_absolute_bound e q d hH L ζ a b h
  obtain ⟨C, hC⟩ : ∃ C : Ideal (𝓞 (hostE ζ a b)),
    C = 𝔠.map (algebraMap (𝓞 (KinE ζ a b)) (𝓞 (hostE ζ a b))) := ⟨_, rfl⟩
  rw [← hC] at hCC ⊢
  have hdne : differentIdeal ℤ (𝓞 (hostE ζ a b)) ≠ ⊥ := by
    intro h0
    have h1 : (differentIdeal ℤ (𝓞 (hostE ζ a b))).absNorm = (discr (hostE ζ a b)).natAbs :=
      absNorm_differentIdeal (hostE ζ a b) (𝓞 (hostE ζ a b))
    rw [h0, Ideal.absNorm_bot] at h1
    exact NumberField.discr_ne_zero (hostE ζ a b) (Int.natAbs_eq_zero.1 h1.symm)
  have hBB : 𝔟 * (σ • 𝔟) ≠ ⊥ := by
    intro h0
    rw [hdiff, h𝔟, h0] at hdne
    simp at hdne
  have hB : 𝔟 ≠ ⊥ := by
    rintro rfl; simp at hBB
  have hB' : σ • 𝔟 ≠ ⊥ := by
    intro h0; rw [h0] at hBB; simp at hBB
  have hCCne : C * (σ • C) ≠ ⊥ := by
    rw [hCC, ne_eq, Ideal.span_singleton_eq_bot]
    exact_mod_cast hN0
  have hC0 : C ≠ ⊥ := by
    rintro rfl; simp at hCCne
  have hC' : σ • C ≠ ⊥ := by
    intro h0; rw [h0] at hCCne; simp at hCCne

  obtain ⟨cC, hcC⟩ : ∃ I : FractionalIdeal (𝓞 (hostE ζ a b))⁰ (hostE ζ a b), I = (C : FractionalIdeal _ _) := ⟨_, rfl⟩
  obtain ⟨cB, hcB⟩ : ∃ I : FractionalIdeal (𝓞 (hostE ζ a b))⁰ (hostE ζ a b), I = (𝔟 : FractionalIdeal _ _) := ⟨_, rfl⟩
  obtain ⟨cC', hcC'⟩ : ∃ I : FractionalIdeal (𝓞 (hostE ζ a b))⁰ (hostE ζ a b),
    I = ((σ • C : Ideal (𝓞 (hostE ζ a b))) : FractionalIdeal _ _) := ⟨_, rfl⟩
  obtain ⟨cB', hcB'⟩ : ∃ I : FractionalIdeal (𝓞 (hostE ζ a b))⁰ (hostE ζ a b),
    I = ((σ • 𝔟 : Ideal (𝓞 (hostE ζ a b))) : FractionalIdeal _ _) := ⟨_, rfl⟩
  have ncC : cC ≠ 0 := by rw [hcC]; exact FractionalIdeal.coeIdeal_ne_zero.2 hC0
  have ncB : cB ≠ 0 := by rw [hcB]; exact FractionalIdeal.coeIdeal_ne_zero.2 hB
  have ncC' : cC' ≠ 0 := by rw [hcC']; exact FractionalIdeal.coeIdeal_ne_zero.2 hC'
  have ncB' : cB' ≠ 0 := by rw [hcB']; exact FractionalIdeal.coeIdeal_ne_zero.2 hB'
  have hd : ((differentIdeal ℤ (𝓞 (hostE ζ a b)) : Ideal (𝓞 (hostE ζ a b))) :
      FractionalIdeal (𝓞 (hostE ζ a b))⁰ (hostE ζ a b)) =
      cB * cB' * FractionalIdeal.spanSingleton _ (bE ζ a b) := by
    rw [hdiff, h𝔟, FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_mul,
      FractionalIdeal.coeIdeal_span_singleton, ← hcB, ← hcB']
    congr 2
  have hN : cC * cC' = FractionalIdeal.spanSingleton _ ((Ideal.absNorm 𝔠 : ℕ) : hostE ζ a b) := by
    rw [hcC, hcC', ← FractionalIdeal.coeIdeal_mul, hCC, FractionalIdeal.coeIdeal_span_singleton]
    congr 1
  have hdual1 : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 (hostE ζ a b))⁰ (hostE ζ a b)) =
      (cB * cB' * FractionalIdeal.spanSingleton _ (bE ζ a b))⁻¹ := by
    rw [← hd, coeIdeal_differentIdeal ℤ ℚ (hostE ζ a b) (𝓞 (hostE ζ a b)), inv_inv]
  have hne' : cC' * cB'⁻¹ ≠ 0 := mul_ne_zero ncC' (inv_ne_zero ncB')
  have hdual : FractionalIdeal.dual ℤ ℚ (cC' * cB'⁻¹) =
      FractionalIdeal.spanSingleton _ ((((Ideal.absNorm 𝔠 : ℕ) : hostE ζ a b) * bE ζ a b)⁻¹) * (cC * cB⁻¹) := by
    rw [FractionalIdeal.dual_eq_mul_inv, hdual1, ← FractionalIdeal.spanSingleton_inv,
      ← FractionalIdeal.spanSingleton_mul_spanSingleton, ← hN]
    exact algG _ _ _ _ _ ncB' ncC
  rw [← hcC, ← hcB]
  have step1 : (∀ y ∈ cC * cB⁻¹, Algebra.trace ℚ (hostE ζ a b) (ξ * x * σ y) ∈ (algebraMap ℤ ℚ).range) ↔
      ξ * x ∈ FractionalIdeal.dual ℤ ℚ (cC' * cB'⁻¹) := by
    rw [FractionalIdeal.mem_dual hne']
    constructor
    · intro hy y' hy'
      have e : σ (σ.symm y') = y' := σ.apply_symm_apply y'
      rw [Algebra.traceForm_apply, ← e]
      apply hy
      rw [hcC, hcB, mem_div_smul σ C 𝔟 hB hB', e, ← hcC', ← hcB']
      exact hy'
    · intro hy y hy'
      have := hy (σ y) (by
        rw [hcC', hcB', ← mem_div_smul σ C 𝔟 hB hB', ← hcC, ← hcB]; exact hy')
      rwa [Algebra.traceForm_apply] at this
  rw [step1, hdual, FractionalIdeal.mem_singleton_mul]
  have hξ' : ξ = -(((Ideal.absNorm 𝔠 : ℕ) : hostE ζ a b) * bE ζ a b)⁻¹ := by
    field_simp
    linear_combination hξ
  constructor
  · intro hx
    exact ⟨-x, fi_neg_mem hx, by rw [hξ']; ring⟩
  · rintro ⟨y', hy', he⟩
    have : x = -y' := by
      rw [hξ'] at he
      have h2 := inv_ne_zero hNb0
      apply mul_left_cancel₀ h2
      linear_combination -he
    rw [this]
    exact fi_neg_mem hy'
end Formalism.HermitianLattices.StabilizerLevels.PfB
