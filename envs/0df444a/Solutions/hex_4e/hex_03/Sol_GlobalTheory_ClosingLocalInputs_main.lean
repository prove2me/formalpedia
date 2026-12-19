-- Prove2me | solution 1 for GlobalTheory.ClosingLocalInputs.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T07:23:30.917208+00:00
-- url     : https://prove2.me/submissions/09d0a23a-104b-4d55-b1e6-461f12d8b2d5

import Mathlib
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_66.hex_07.Def_Formalism_SharpRestriction_LevelLetterCocycles_TypePrimeCongruences
import Definitions.hex_8d.hex_d5.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_ResidualIrreducibleRankR
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_e2.hex_57.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__OneSubPhiOntoOfFilZero_780206c7eb754b4a
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_e1.hex_86.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConclusionOfLocalConditionsStatement
import Definitions.hex_ea.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallinePeriodBoundAllConstantGeFortyStatement
import Definitions.hex_7f.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TheoremTbOfLocalBlochKatoDualityEulerStatement
import Definitions.hex_14.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoLocalAllOfTateDualityEulerCharStatement
import Definitions.hex_e8.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalAbsorptionLengthBoundOfBlochKatoStatement
import Definitions.hex_59.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualRepSpansMatrixAlgebraOfGoodPoint
import Definitions.hex_fc.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LemmaOpenOfIntegrality
import Definitions.hex_65.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_Conclusion41OfHyp
import Theorems.hex_11.hex_b8.Thm_GlobalTheory_ClosingLocalInputs_galoisFamilyConditions_of_sumRepresentations
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_17.hex_bb.Thm_GlobalTheory_Pass_residualRep_spans_matrixAlgebra_of_goodPoint
import Theorems.hex_6b.hex_20.Thm_GlobalTheory_T_blochKatoLocal_all_of_tateDuality_eulerChar
import Theorems.hex_f5.hex_12.Thm_GlobalTheory_T_conclusion_of_local_conditions
import Theorems.hex_0a.hex_18.Thm_GlobalTheory_T_crystallinePeriodBound_all_constant_ge_forty
import Theorems.hex_f7.hex_ae.Thm_GlobalTheory_T_local_absorption_length_bound_of_blochKato
import Theorems.hex_44.hex_ce.Thm_GlobalTheory_T_theorem_tb_of_local_blochKato_duality_euler
import Theorems.hex_9d.hex_0c.Thm_GlobalTheory_supplier_type_prime_all


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass Formalism.MainNotions.PairedCharacterCondition Formalism.MainNotions.PairedCharacterCondition.CongruenceModules
open GlobalTheory GlobalTheory.ClosingLocalInputs
namespace GlobalTheory.ClosingLocalInputs
theorem _root_.solution : GlobalTheory.Published.GlobalArtinReciprocity → GlobalTheory.Published.BhattScholzeIntegral → GlobalTheory.Published.FontaineBcris →
    GlobalTheory.Published.BlochKatoLocal → Formalism.GaloisCohomology.LocalTateDualityK → Formalism.GaloisCohomology.LocalEulerCharK →
    ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F),
    ∀ (C : ℝ) (CT : ℕ), 40 ≤ CT → 8 * (CT : ℝ) ≤ C → (∃ P : Pend D, admDZ P ∧ EigSpan P) →
    SumRepresentations.tie0 D → SumRepresentations.adm1 D → SumRepresentations.adm2 D → SumRepresentations.adm5 D → SumRepresentations.Conclusion41 D → SumRepresentations.ConclusionG5 D → SumRepresentations.ConclusionG6 D →
    ResidualIrreducibleRankR D → GlobalTheory.TypeLeaf.SerLoc D → TypePrimeCongruences.TypePrimeWildIdempotentChoice D → TieInePoly D → tieChi (D := D) →
    PairedCharacterCondition.aux₃ (D := D) C CT := by
  intro hGAR hBS hFB hBKL hLTD hLEC D HW F Cm C CT hCT hC hP htie0 hadm1 hadm2 hadm5 h41 hG5 hG6 hN9 hSer hO
    hIne hChi
  obtain ⟨P, hDZ, hEig⟩ := hP
  have hT : admT (D := D) CT := GlobalTheory.T.crystallinePeriodBound_all_constant_ge_forty hBS hFB hBKL hLTD hLEC D HW F Cm CT hCT
  have hLOC : LocalPushoutProposition (D := D) := GlobalTheory.T.local_absorption_length_bound_of_blochKato hBKL hLTD hLEC D HW F Cm
  have hRbar : ResidualAbsIrreducible (D := D) := GlobalTheory.Pass.residualRep_spans_matrixAlgebra_of_goodPoint D hN9
  have hN5g : TypePrimeChoiceLemmas (D := D) := GlobalTheory.supplier_type_prime_all D ⟨hadm5, h41, hN9, hO⟩
  have hTB : admTB (D := D) HW F := GlobalTheory.T.theorem_tb_of_local_blochKato_duality_euler hBKL hLTD hLEC D HW F Cm
  have hBK : admBK (D := D) := GlobalTheory.T.blochKatoLocal_all_of_tateDuality_eulerChar hBKL hLTD hLEC D
  exact GlobalTheory.T.conclusion_of_local_conditions hGAR D P HW F C CT hC hadm5 hEig hIne hT hLOC hRbar hN5g hDZ
    (galoisFamilyConditions_of_sumRepresentations D h41) hG5 hG6 hSer hTB hBK hadm1 hadm2 htie0 hChi
end GlobalTheory.ClosingLocalInputs
