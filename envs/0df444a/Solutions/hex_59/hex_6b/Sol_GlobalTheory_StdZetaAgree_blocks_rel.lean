-- Prove2me | solution 1 for GlobalTheory.StdZetaAgree.blocks_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:14:21.572623+00:00
-- url     : https://prove2.me/submissions/0f99a1e5-f905-44a8-8c37-18cb6354fc13

import Mathlib
import Definitions.hex_5c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMixModelB
import Definitions.hex_d2.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAwayUnitOfPowEqOne
import Definitions.hex_76.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKOOfIsGLO
import Definitions.hex_ca.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallFStdB
import Definitions.hex_b6.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaIntegralStandardPairFirstEqSecond
import Theorems.hex_87.hex_5c.Thm_GlobalTheory_StdZetaAgree_jacobi_blocks
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_c6.hex_13.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_X0
import Theorems.hex_2e.hex_d1.Thm_Formalism_FourierDecayAlt_P_OperatorRepresentations_Rep_ext
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_97.hex_de.Thm_GlobalTheory_IsLogBounded_det
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_f2.hex_e9.Thm_GlobalTheory_SplitFlip_frameMatrixFirstColumnBlock_mul_apply
import Theorems.hex_67.hex_7d.Thm_GlobalTheory_SplitFlip_frameMatrixSecondColumnBlock_mul_apply
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_39.hex_23.Thm_P2M_GlobalTheory_IsLogBounded_toBlocks___b00fad5b7664
import Theorems.hex_df.hex_52.Thm_P2M_GlobalTheory_IsLogBounded_toBlocks___f2ef8e35587e
import Theorems.hex_3f.hex_90.Thm_PI_PolynomialProperness_GN_mul_inv
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta Formalism.L2.DIV IsDedekindDomain NumberField MeasureTheory Matrix
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest GlobalTheory.SqTop GlobalTheory.SqTower GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames GlobalTheory.ChainFr GlobalTheory.SquareDict GlobalTheory.SquareComm GlobalTheory.BigNZ GlobalTheory.FlipMatch GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (spV spW spW₁ spV₁ Num IsTripleOf IsDatumA IsDatumB incM)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep Acts SInf At piW psiLoc chrW)
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open GlobalTheory.TopFlip
open GlobalTheory GlobalTheory.StdZetaAgree
open GlobalTheory.StdPairCone
namespace GlobalTheory.StdZetaAgree
theorem _root_.solution {k : Type} [Field k] {a a' : ℕ} (h : GL (Fin (a + a')) k) :
    h.val.det * (blk₁ (X0 k (finSumFinEquiv : Fin a ⊕ Fin a' ≃ Fin (a + a')) * (invT h).val)).det = (blk₂ (Y0 k (finSumFinEquiv : Fin a ⊕ Fin a' ≃ Fin (a + a')) * h.val)).det ∧
      blk₁ (Y0 k (finSumFinEquiv : Fin a ⊕ Fin a' ≃ Fin (a + a')) * h.val) * (blk₁ (X0 k (finSumFinEquiv : Fin a ⊕ Fin a' ≃ Fin (a + a')) * (invT h).val))ᵀ +
        blk₂ (Y0 k (finSumFinEquiv : Fin a ⊕ Fin a' ≃ Fin (a + a')) * h.val) * (blk₂ (X0 k (finSumFinEquiv : Fin a ⊕ Fin a' ≃ Fin (a + a')) * (invT h).val))ᵀ = 0 := by
  set H : Matrix (Fin a ⊕ Fin a') (Fin a ⊕ Fin a') k := h.val.submatrix finSumFinEquiv finSumFinEquiv with hH
  set G : Matrix (Fin a ⊕ Fin a') (Fin a ⊕ Fin a') k := (h⁻¹).val.submatrix finSumFinEquiv finSumFinEquiv with hG
  have e : H * G = 1 := by
    rw [hH, hG, Matrix.submatrix_mul_equiv, Units.mul_inv, Matrix.submatrix_one_equiv]
  obtain ⟨e1, e2⟩ := jacobi_blocks H G e
  have x1 : (blk₁ (X0 k (finSumFinEquiv : Fin a ⊕ Fin a' ≃ Fin (a + a')) * (invT h).val))ᵀ = G.toBlocks₁₁ := by
    ext i j; exact frameMatrixFirstColumnBlock_mul_apply (finSumFinEquiv : Fin a ⊕ Fin a' ≃ Fin (a + a')) (invT h).val j (Fin.castAdd a' i)
  have x2 : (blk₂ (X0 k (finSumFinEquiv : Fin a ⊕ Fin a' ≃ Fin (a + a')) * (invT h).val))ᵀ = G.toBlocks₂₁ := by
    ext i j; exact frameMatrixFirstColumnBlock_mul_apply (finSumFinEquiv : Fin a ⊕ Fin a' ≃ Fin (a + a')) (invT h).val j (Fin.natAdd a i)
  have y1 : blk₁ (Y0 k (finSumFinEquiv : Fin a ⊕ Fin a' ≃ Fin (a + a')) * h.val) = H.toBlocks₂₁ := by
    ext i j; exact frameMatrixSecondColumnBlock_mul_apply (finSumFinEquiv : Fin a ⊕ Fin a' ≃ Fin (a + a')) h.val i (Fin.castAdd a' j)
  have y2 : blk₂ (Y0 k (finSumFinEquiv : Fin a ⊕ Fin a' ≃ Fin (a + a')) * h.val) = H.toBlocks₂₂ := by
    ext i j; exact frameMatrixSecondColumnBlock_mul_apply (finSumFinEquiv : Fin a ⊕ Fin a' ≃ Fin (a + a')) h.val i (Fin.natAdd a j)
  have hd : H.det = h.val.det := Matrix.det_submatrix_equiv_self _ _
  refine ⟨?_, by rw [x1, x2, y1, y2]; exact e2⟩
  rw [← Matrix.det_transpose (blk₁ _), x1, y2, ← hd]; exact e1
end GlobalTheory.StdZetaAgree
