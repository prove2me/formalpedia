-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CsStages.jhMult_mul_extTensor_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:12:00.152043+00:00
-- url     : https://prove2.me/submissions/2775ddf9-02a8-4c2b-a3af-208dcb6d619f

import Mathlib
import Definitions.hex_0a.hex_c0.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_LUnlinkedComm
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_a9.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSubquotientOfEquiv
import Definitions.hex_68.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetModuleInStagesRefinedBlocks
import Definitions.hex_ca.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelativeJacquetPiExteriorTensorEquivNormalized
import Definitions.hex_a9.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSubquotientRelativeJacquetBlockLevi
import Definitions.hex_86.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PiExteriorTensorFlattenedIndexEquivNested
import Definitions.hex_88.hex_27.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ParabolicModulusSqrtCharRefinedBlocksInStages
import Definitions.hex_d3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FinSigmaFinEquivSymmStrictMonoToLex
import Definitions.hex_b7.hex_11.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JordanHolderMultiplicityJacquetEqBorelJacquetOfS
import Definitions.hex_18.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JhMultMulLeOfSteps
import Definitions.hex_74.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleSubquotientTwoBlockConstituents
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_e1.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityTransitiveLe
import Theorems.hex_2b.hex_f9.Thm_GlobalTheory_CompanionTheory_CsStages_jhMult_mul_extLeft_le
import Theorems.hex_e7.hex_ca.Thm_GlobalTheory_CompanionTheory_CsStages_jhMult_mul_extRight_le
import Theorems.hex_51.hex_a3.Thm_GlobalTheory_CompanionTheory_CsStages_one_le_jhMult_self
import Theorems.hex_d9.hex_fd.Thm_GlobalTheory_SmGL_MultiIrr_tensorCons_tmul
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Cos GlobalTheory.JacStages
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CsStages
open GlobalTheory.ParIndExact TensorProduct
open GlobalTheory.SmGL.MultiIrr (tensorCons tensorCons_tmul)
variable {G H V W U V' : Type} [Group G] [Group H] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U] [AddCommGroup V'] [Module ℂ V']
variable {W' : Type} [AddCommGroup W'] [Module ℂ W']
namespace GlobalTheory.CompanionTheory.CsStages
theorem _root_.solution (σ : Representation ℂ G V) (A : Representation ℂ G V')
    (τ : Representation ℂ H W) (B : Representation ℂ H W') :
    jhMult σ A * jhMult τ B ≤ jhMult (extTensor σ τ) (extTensor A B) := by
  refine le_trans (mul_le_mul' le_rfl ?_) (jhMult_mul_extLeft_le σ A B (extTensor σ τ))
  calc jhMult τ B = jhMult τ B * 1 := (mul_one _).symm
    _ ≤ jhMult τ B * jhMult (extTensor σ τ) (extTensor σ τ) := mul_le_mul' le_rfl (one_le_jhMult_self _)
    _ ≤ _ := jhMult_mul_extRight_le τ B σ (extTensor σ τ)
end GlobalTheory.CompanionTheory.CsStages
