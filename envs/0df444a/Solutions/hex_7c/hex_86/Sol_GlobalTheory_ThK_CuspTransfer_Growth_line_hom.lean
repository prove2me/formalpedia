-- Prove2me | solution 1 for GlobalTheory.ThK.CuspTransfer.Growth.line_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-08T03:59:14.404487+00:00
-- url     : https://prove2.me/submissions/9c81ef77-960d-4934-83b5-f7ded9d9fd71

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_ca.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneOrthogonalGramRestrictionStatement
import Definitions.hex_44.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsConstAlong
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToGAd
import Definitions.hex_b3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsInd
import Definitions.hex_93.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOfIsSm
import Definitions.hex_6c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineToGAdDerivative
import Definitions.hex_4e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDerivativeAdditive
import Definitions.hex_c5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxCompactConjugate
import Definitions.hex_39.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicPlaneConstantTermGrowth
import Definitions.hex_f4.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableAtFoldrLineDer
import Definitions.hex_ea.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLineContinuous
import Definitions.hex_96.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModerateGrowthOfHasCompactSupport
import Definitions.hex_3e.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewPlaneJacobianIdentityStatement
import Definitions.hex_9d.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelLineDerivativeCommutatorStatement
import Definitions.hex_dc.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KFiniteFunctionsCompactBoundStatement
import Definitions.hex_32.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewPlaneStabilizerActionStatement
import Definitions.hex_fe.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelSetLineDecompositionStatement
import Definitions.hex_34.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewPlaneIntertwiningIdentity
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_9d.hex_06.Thm_GlobalTheory_AdelicU_mem_infPts
import Theorems.hex_65.hex_48.Thm_GlobalTheory_AutMult_IsIsotypicAlg_refl
import Theorems.hex_54.hex_6c.Thm_GlobalTheory_CuspMult_IsFinIso_refl
import Theorems.hex_bf.hex_62.Thm_GlobalTheory_EisCont_Dominated_refl
import Theorems.hex_5b.hex_ff.Thm_GlobalTheory_Ker_ScalarProduct_BM_add_smul
import Theorems.hex_1d.hex_84.Thm_GlobalTheory_LeviHC_LineLie_archMat_injective
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl
import Theorems.hex_be.hex_15.Thm_GlobalTheory_MultMem_LinOn_add_smul
import Theorems.hex_f1.hex_27.Thm_GlobalTheory_Orb_IsQuotMeasure_smul_left
import Theorems.hex_2f.hex_78.Thm_GlobalTheory_Orb_IsQuotMeasure_smul_right
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ComplexConjugate
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.CuspTransfer GlobalTheory.ThK.CuspTransfer.Growth
open GlobalTheory.SiegelSet GlobalTheory.UAut
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
namespace GlobalTheory.ThK.CuspTransfer.Growth
theorem _root_.solution (h : IsCMExt F E σ) {γ : ℝ → GAd σ J} (hγ : IsRealLine σ J γ) :
    γ 0 = 1 ∧ (∀ s t, γ (s + t) = γ s * γ t) ∧ ∀ t, γ t ∈ infPts σ J := by
  obtain ⟨w, τ, Z, -, hy⟩ := hγ
  choose y e1 e2 using hy
  have inj := GlobalTheory.LeviHC.LineLie.archMat_injective (J := J) h τ
  refine ⟨?_, fun s t => ?_, fun t => ?_⟩
  · rw [e1, show y 0 = 1 from inj (by rw [e2, zero_smul, NormedSpace.exp_zero, map_one]), map_one]
  · rw [e1, e1, e1, ← map_mul, show y (s + t) = y s * y t from inj (by
      rw [map_mul, e2, e2, e2, add_smul, Matrix.exp_add_of_commute]
      exact ((Commute.refl Z).smul_left s).smul_right t)]
  · rw [e1]; exact mem_infPts.2 (projFin_embArch _ _ _ _)
end GlobalTheory.ThK.CuspTransfer.Growth
