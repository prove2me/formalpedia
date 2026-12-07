-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__functionalEquation_classHecke_d09b128f5f4c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:32:18.925634+00:00
-- url     : https://prove2.me/submissions/f4ac202a-7275-46e9-ad73-f4a7e8eefe16

import Mathlib
import Definitions.hex_ba.hex_62.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PartialZetaFunctionalEquation_ee0156e8c041b1a2
import Definitions.hex_81.hex_10.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsHeckeCharacterOfClassGroup
import Definitions.hex_8e.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardOpenSubgroupLeKerInv
import Definitions.hex_93.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConductorEqTopOfStandardOpen
import Definitions.hex_e4.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InfiniteEmbeddingMemStandardOpenSubgroup
import Definitions.hex_e4.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiscrNormConductorEqDFOfUnramified
import Definitions.hex_26.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootNumberEqDifferentCoeff
import Definitions.hex_36.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModuleSectionMemStandardOpenSubgroup
import Definitions.hex_5d.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumAddCharOfMulMulOfMulInv
import Definitions.hex_12.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FunctionalEquationOfUnramified
import Definitions.hex_33.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_PartialZetaFunctionalEquation
import Theorems.hex_51.hex_14.Thm_GlobalTheory_CompanionTheory_PartialZeta_coeff_classHecke
import Theorems.hex_7e.hex_b0.Thm_GlobalTheory_CompanionTheory_PartialZeta_discrNormConductor_eq_dF_of_unramified
import Theorems.hex_eb.hex_de.Thm_GlobalTheory_CompanionTheory_PartialZeta_fe_of_parts
import Theorems.hex_83.hex_13.Thm_GlobalTheory_CompanionTheory_PartialZeta_gammaFactor_eq_of_unramified
import Theorems.hex_3e.hex_0c.Thm_GlobalTheory_CompanionTheory_PartialZeta_rootNumber_eq_coeff_different
import Theorems.hex_8c.hex_80.Thm_GlobalTheory_CompanionTheory_PartialZeta_standardOpenSubgroup_le_ker
import Theorems.hex_10.hex_29.Thm_GlobalTheory_CompanionTheory_PartialZeta_standardOpenSubgroup_le_ker_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GroundTheory.Global GroundTheory.Global.IdeleGroup GlobalTheory.CompanionTheory.PartialZeta
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.Hypotheses₂
theorem _root_.solution [IsTotallyReal F] (ψ : AddChar (Additive (ClassGroup (𝓞 F))) ℂ)
    (D : (Ideal (𝓞 F))⁰) (hD : (D : Ideal (𝓞 F)) = differentIdeal ℤ (𝓞 F))
    (s : ℂ) (h1 : ∀ n : ℕ, s ≠ -2 * n) (h2 : ∀ n : ℕ, 1 - s ≠ -2 * n) :
    (GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization.dF F : ℂ) ^ (s / 2) * Complex.Gammaℝ s ^ Module.finrank ℚ F * (classHecke ψ).continuedLFunction s =
      ψ (Additive.ofMul (ClassGroup.mk0 D)) * ((GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization.dF F : ℂ) ^ ((1 - s) / 2) *
        Complex.Gammaℝ (1 - s) ^ Module.finrank ℚ F * ((classHecke ψ)⁻¹).continuedLFunction (1 - s)) := by
  have hU := standardOpenSubgroup_le_ker ψ
  have h := fe_of_parts F (classHecke ψ) (discrNormConductor_eq_dF_of_unramified F _ hU)
    (gammaFactor_eq_of_unramified F _ hU)
    (gammaFactor_eq_of_unramified F _ (standardOpenSubgroup_le_ker_inv F _ hU))
    (rootNumber_eq_coeff_different F _ hU) s h1 h2
  rw [← hD, coeff_classHecke ψ _ (nonZeroDivisors.coe_ne_zero D)] at h
  exact h
end GlobalTheory.CompanionTheory.Hypotheses₂
