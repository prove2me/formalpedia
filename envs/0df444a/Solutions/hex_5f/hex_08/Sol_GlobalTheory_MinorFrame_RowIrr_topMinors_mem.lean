-- Prove2me | solution 1 for GlobalTheory.MinorFrame.RowIrr.topMinors_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:34:07.781112+00:00
-- url     : https://prove2.me/submissions/ec3c118c-b67a-4429-9cb5-89404f6bd0d7

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_8f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinPt
import Definitions.hex_34.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplTupBijective
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_a7.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdMinorsMemInv
import Definitions.hex_65.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalBasePtTopMinors
import Definitions.hex_cc.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColSubEqDetCharSmulOfMemInv
import Definitions.hex_34.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BigMatConjTransposeMul
import Definitions.hex_49.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDetCharInvariantsLeSpanProdMaximalMinors
import Definitions.hex_e7.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDetCharInvariantsRowSubstitutionIrreducible
import Theorems.hex_6b.hex_83.Thm_GlobalTheory_MinorFrame_RowIrr_exists_unitary_eval_ne
import Theorems.hex_33.hex_0b.Thm_GlobalTheory_MinorFrame_RowIrr_rowSub_lowScal_zero_mem
import Theorems.hex_88.hex_c9.Thm_GlobalTheory_MinorFrame_RowIrr_rowSub_lowScal_zero_of_mem_inv
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_HeckeGal_IsLAdicOf_inv
import Theorems.hex_2a.hex_e6.Thm_GlobalTheory_LFun_UnrAt_inv
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_71.hex_94.Thm_GlobalTheory_Phase_IsMu_inv
import Theorems.hex_44.hex_c2.Thm_GlobalTheory_Phase_Ph_inv
import Theorems.hex_b2.hex_34.Thm_GlobalTheory_SmGL_IsSmoothChar_inv
import Theorems.hex_26.hex_9e.Thm_GlobalTheory_SplitFlip_IsCoeffRing_inv
import Theorems.hex_d1.hex_14.Thm_GlobalTheory_SplitFlip_IsRightTranslationIsometric_inv
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GlobalTheory GlobalTheory.MinorFrame GlobalTheory.MinorFrame.RowIrr
open GlobalTheory.MinorFrame
variable {ι : Type} [Fintype ι]
namespace GlobalTheory.MinorFrame.RowIrr
theorem _root_.solution {a d : ℕ} (h : a ≤ d) (n : ι → ℕ) (S : Submodule ℂ (Pol ι d a)) (hSI : S ≤ inv a d n)
    (hS : ∀ (κ : ι → Matrix.unitaryGroup (Fin d) ℂ), ∀ P ∈ S, rowSub (fun τ => (κ τ : Matrix (Fin d) (Fin d) ℂ)) P ∈ S)
    (hS0 : S ≠ ⊥) : topMinors h n ∈ S := by
  obtain ⟨P, hPS, hP0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hS0
  obtain ⟨κ, hκ⟩ := exists_unitary_eval_ne h P hP0
  set P' := rowSub (fun τ => (κ τ : Matrix (Fin d) (Fin d) ℂ)) P
  have h1 : rowSub (fun _ => lowScal d a 0) P' ∈ S := rowSub_lowScal_zero_mem S hS P' (hS κ P hPS)
  rw [rowSub_lowScal_zero_of_mem_inv h n P' (hSI (hS κ P hPS))] at h1
  have := S.smul_mem (eval (basePt ι d a) P')⁻¹ h1
  rwa [smul_smul, inv_mul_cancel₀ hκ, one_smul] at this
end GlobalTheory.MinorFrame.RowIrr
