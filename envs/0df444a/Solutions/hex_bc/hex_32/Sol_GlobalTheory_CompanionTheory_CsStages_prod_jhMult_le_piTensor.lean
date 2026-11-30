-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CsStages.prod_jhMult_le_piTensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:22:46.191498+00:00
-- url     : https://prove2.me/submissions/2e88f652-1a8b-440f-ace0-922edcdc079f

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
import Theorems.hex_53.hex_ba.Thm_GlobalTheory_CompanionTheory_CsStages_jhMult_mul_extTensor_le
import Theorems.hex_3b.hex_4e.Thm_GlobalTheory_CompanionTheory_CsStages_consHom_surjective
import Theorems.hex_be.hex_2b.Thm_GlobalTheory_CompanionTheory_CsStages_piTensor_cons_equiv
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_3c.hex_b2.Thm_GlobalTheory_JHMult_jhMult_ne_zero_iff
import Theorems.hex_3c.hex_b6.Thm_GlobalTheory_JacStages_isSubquotient_of_equiv
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_SmGL_EmptyBlocks_jhMult_comp_surjective
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_d9.hex_fd.Thm_GlobalTheory_SmGL_MultiIrr_tensorCons_tmul
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_14.hex_2e.Thm_GlobalTheory_SmGL_jhMult_congr_left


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
namespace GlobalTheory.CompanionTheory.CsStages
theorem _root_.solution : ∀ (s : ℕ) (Γ : Fin s → Type) [∀ a, Group (Γ a)] (X W : Fin s → Type)
    [∀ a, AddCommGroup (X a)] [∀ a, Module ℂ (X a)] [∀ a, AddCommGroup (W a)] [∀ a, Module ℂ (W a)]
    (σ : ∀ a, Representation ℂ (Γ a) (W a)) (A : ∀ a, Representation ℂ (Γ a) (X a)),
    ∏ a, jhMult (σ a) (A a) ≤ jhMult (piTensor σ) (piTensor A) := by
  intro s
  induction s with
  | zero =>
    intro Γ _ X W _ _ _ _ σ A
    rw [Finset.univ_eq_empty, Finset.prod_empty]
    refine Order.one_le_iff_ne_zero.2 (jhMult_ne_zero_iff.2 (isSubquotient_of_equiv
      (Representation.Equiv.mk ((PiTensorProduct.isEmptyEquiv (Fin 0)).trans
        (PiTensorProduct.isEmptyEquiv (Fin 0)).symm) fun g => ?_)))
    rw [Subsingleton.elim g 1, map_one, map_one]
    rfl
  | succ s ih =>
    intro Γ _ X W _ _ _ _ σ A
    rw [Fin.prod_univ_succ]
    obtain ⟨φ⟩ := piTensor_cons_equiv σ
    obtain ⟨ψ⟩ := piTensor_cons_equiv A
    rw [← jhMult_congr_left φ, ← jhMult_congr_right _ ψ,
      GlobalTheory.SmGL.EmptyBlocks.jhMult_comp_surjective _ (consHom_surjective Γ)]
    exact le_trans (mul_le_mul' le_rfl (ih _ _ _ (fun i => σ i.succ) fun i => A i.succ))
      (jhMult_mul_extTensor_le _ _ _ _)
end GlobalTheory.CompanionTheory.CsStages
