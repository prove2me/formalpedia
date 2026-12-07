-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PFTBound.pFT_continuous_bounded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:20:16.304432+00:00
-- url     : https://prove2.me/submissions/eb384177-bb89-4278-b35d-6a90a941454d

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_ee.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Aq
import Definitions.hex_1f.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PureTensorDecompositionLocal
import Definitions.hex_19.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalEquationThirdHypothesis
import Definitions.hex_ea.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalEquationNinthHypothesis
import Definitions.hex_af.hex_62.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierContinuousBoundedSupport
import Theorems.hex_c2.hex_43.Thm_GlobalTheory_CompanionTheory_PFTBound_exists_entry_bound
import Theorems.hex_aa.hex_16.Thm_GlobalTheory_CompanionTheory_PFTBound_exists_mx_bound
import Theorems.hex_56.hex_f5.Thm_GlobalTheory_CompanionTheory_PFTBound_ftN_mem
import Theorems.hex_f3.hex_ee.Thm_GlobalTheory_CompanionTheory_PureTensorFourier_a3
import Theorems.hex_af.hex_f5.Thm_GlobalTheory_CompanionTheory_PureTensor_LCC_mul
import Theorems.hex_2f.hex_2d.Thm_GlobalTheory_CompanionTheory_PureTensor_k2pt
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_ab.hex_2f.Thm_GroundTheory_Automorphic_FourierWhittaker_IsUSmooth_continuous
import Theorems.hex_e2.hex_b6.Thm_GroundTheory_Automorphic_GodementSectionLocal_mem_schwartzBruhat2
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.DampedZetaMajorant GlobalTheory.CompanionTheory.GL2Unfolding GlobalTheory.CompanionTheory.GJTwo
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PFTBound
namespace GlobalTheory.CompanionTheory.PFTBound
theorem _root_.solution : ForS fun F _ _ _ _ _ _ ψ => ∀ Φ ∈ LFS.SB F,
    Continuous (fun q : Matrix (Fin 2) (Fin 2) F × (Fin 2 → F) => pFT ψ Φ q.1 q.2) ∧
    ∃ C R : ℝ, 0 ≤ C ∧ ∀ A ξ, ‖pFT ψ Φ A ξ‖ ≤ C ∧
      (pFT ψ Φ A ξ ≠ 0 → (∀ i j, (modulus (A i j) : ℝ) ≤ R) ∧ mx ξ ≤ R) := by
  intro F _ _ _ _ _ _ ψ hψ Φ hΦ
  obtain ⟨n, Φ₁, Φ₂, h₁, h₂, hs⟩ := GlobalTheory.CompanionTheory.PureTensor.k2pt F ψ hψ Φ hΦ
  have hsum : ∀ A ξ, pFT ψ Φ A ξ = ∑ i, Φ₁ i A * ftN ψ (Φ₂ i) ξ :=
    (GlobalTheory.CompanionTheory.PureTensorFourier.a3 F ψ hψ n Φ Φ₁ Φ₂ h₁ h₂ hs).1
  have hg : ∀ i, IsLocallyConstant (ftN ψ (Φ₂ i)) ∧ HasCompactSupport (ftN ψ (Φ₂ i)) :=
    fun i => GodementSectionLocal.mem_schwartzBruhat2.1 (ftN_mem ψ hψ (h₂ i))
  have hc₁ : ∀ i, Continuous (Φ₁ i) := fun i => (h₁ i).1.continuous
  have hc₂ : ∀ i, Continuous (ftN ψ (Φ₂ i)) := fun i => (hg i).1.continuous
  refine ⟨?_, ?_⟩
  · have e : (fun q : Matrix (Fin 2) (Fin 2) F × (Fin 2 → F) => pFT ψ Φ q.1 q.2) =
        fun q => ∑ i, Φ₁ i q.1 * ftN ψ (Φ₂ i) q.2 := funext fun q => hsum q.1 q.2
    rw [e]
    exact continuous_finset_sum _ fun i _ =>
      ((hc₁ i).comp continuous_fst).mul ((hc₂ i).comp continuous_snd)
  · choose B₁ hB₁ using fun i => (hc₁ i).bounded_above_of_compact_support (h₁ i).2
    choose B₂ hB₂ using fun i => (hc₂ i).bounded_above_of_compact_support (hg i).2
    choose R₁ hR₁ hR₁' using fun i => exists_entry_bound (h₁ i).2.isCompact
    choose R₂ hR₂ hR₂' using fun i => exists_mx_bound (hg i).2.isCompact
    have hB₁0 : ∀ i, 0 ≤ B₁ i := fun i => (norm_nonneg _).trans (hB₁ i 0)
    have hB₂0 : ∀ i, 0 ≤ B₂ i := fun i => (norm_nonneg _).trans (hB₂ i 0)
    refine ⟨∑ i, B₁ i * B₂ i, ∑ i, (R₁ i + R₂ i),
      Finset.sum_nonneg fun i _ => mul_nonneg (hB₁0 i) (hB₂0 i), fun A ξ => ⟨?_, fun hne => ?_⟩⟩
    · rw [hsum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul]
      exact mul_le_mul (hB₁ i A) (hB₂ i ξ) (norm_nonneg _) (hB₁0 i)
    · rw [hsum] at hne
      obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      have hA : Φ₁ i A ≠ 0 := left_ne_zero_of_mul hi
      have hξ : ftN ψ (Φ₂ i) ξ ≠ 0 := right_ne_zero_of_mul hi
      have hle : R₁ i + R₂ i ≤ ∑ i, (R₁ i + R₂ i) :=
        Finset.single_le_sum (f := fun i => R₁ i + R₂ i)
          (fun i _ => add_nonneg (hR₁ i) (hR₂ i)) (Finset.mem_univ i)
      refine ⟨fun a b => ?_, ?_⟩
      · have := hR₁' i A (subset_tsupport _ hA) a b
        linarith [hR₂ i]
      · have := hR₂' i ξ (subset_tsupport _ hξ)
        linarith [hR₁ i]
end GlobalTheory.CompanionTheory.PFTBound
