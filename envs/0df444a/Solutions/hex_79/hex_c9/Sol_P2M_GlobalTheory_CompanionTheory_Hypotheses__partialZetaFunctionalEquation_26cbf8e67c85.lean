-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__partialZetaFunctionalEquation_26cbf8e67c85
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:35:16.559616+00:00
-- url     : https://prove2.me/submissions/e1ba9d60-3cc5-41fd-b027-c005bd85eb36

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
import Theorems.hex_26.hex_27.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__isPartialZeta_zetaOfClass_87284e28bd03
import Theorems.hex_63.hex_98.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__isPartialZeta_zetaOfClassInv_60f9538c3782
import Theorems.hex_88.hex_ad.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__functionalEquation_classHecke_d09b128f5f4c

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
namespace GlobalTheory.CompanionTheory.Hypotheses₂
theorem _root_.solution : GlobalTheory.Published.PartialZetaFunctionalEquation := by
  intro F _ _ _ C C' D hD hC
  refine ⟨GlobalTheory.CompanionTheory.Hypotheses₂.zetaOfClass C, GlobalTheory.CompanionTheory.Hypotheses₂.zetaOfClassInv C',
    GlobalTheory.CompanionTheory.Hypotheses₂.isPartialZeta_zetaOfClass C, GlobalTheory.CompanionTheory.Hypotheses₂.isPartialZeta_zetaOfClassInv C', fun s h1 h2 => ?_⟩
  rw [GlobalTheory.CompanionTheory.Hypotheses₂.zetaOfClass, GlobalTheory.CompanionTheory.Hypotheses₂.zetaOfClassInv, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  have h := GlobalTheory.CompanionTheory.Hypotheses₂.functionalEquation_classHecke ψ D hD s h1 h2
  have e : ψ (Additive.ofMul C⁻¹) * ψ (Additive.ofMul (ClassGroup.mk0 D)) = ψ (Additive.ofMul C') := by
    rw [← AddChar.map_add_eq_mul, ← ofMul_mul, ← hC, inv_mul_cancel_left]
  calc _ = ((Fintype.card (ClassGroup (𝓞 F)) : ℂ)⁻¹ * ψ (Additive.ofMul C⁻¹)) *
        ((GlobalTheory.IndefiniteRowSideFullHecke.OmegaFactorization.dF F : ℂ) ^ (s / 2) * Complex.Gammaℝ s ^ Module.finrank ℚ F *
          (GlobalTheory.CompanionTheory.PartialZeta.classHecke ψ).continuedLFunction s) := by ring
    _ = _ := by
      rw [h, ← e]
      ring
end GlobalTheory.CompanionTheory.Hypotheses₂
