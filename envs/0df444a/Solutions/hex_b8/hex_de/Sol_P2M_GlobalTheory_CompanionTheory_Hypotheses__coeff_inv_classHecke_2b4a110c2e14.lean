-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__coeff_inv_classHecke_2b4a110c2e14
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:21:44.571795+00:00
-- url     : https://prove2.me/submissions/21f294ce-c118-44b1-8bf5-a483438617ab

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
import Theorems.hex_c2.hex_9e.Thm_GlobalTheory_CompanionTheory_PartialZeta_coeff_inv_mul_coeff
import Theorems.hex_8c.hex_80.Thm_GlobalTheory_CompanionTheory_PartialZeta_standardOpenSubgroup_le_ker
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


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
theorem _root_.solution (ψ : AddChar (Additive (ClassGroup (𝓞 F))) ℂ) (J : (Ideal (𝓞 F))⁰) :
    ((classHecke ψ)⁻¹).coeff (J : Ideal (𝓞 F)) = ψ (Additive.ofMul (ClassGroup.mk0 J)⁻¹) := by
  have hJ : (J : Ideal (𝓞 F)) ≠ ⊥ := nonZeroDivisors.coe_ne_zero J
  have h1 := coeff_inv_mul_coeff F (classHecke ψ) (standardOpenSubgroup_le_ker ψ) J hJ
  rw [coeff_classHecke ψ J hJ] at h1
  have h2 : ψ (Additive.ofMul (ClassGroup.mk0 J)⁻¹) * ψ (Additive.ofMul (ClassGroup.mk0 J)) = 1 := by
    rw [← AddChar.map_add_eq_mul, ← ofMul_mul, inv_mul_cancel, ofMul_one, AddChar.map_zero_eq_one]
  exact mul_right_cancel₀ (right_ne_zero_of_mul_eq_one h2) (h1.trans h2.symm)
end GlobalTheory.CompanionTheory.Hypotheses₂
