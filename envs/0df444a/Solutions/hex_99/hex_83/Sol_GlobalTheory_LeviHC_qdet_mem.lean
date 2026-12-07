-- Prove2me | solution 1 for GlobalTheory.LeviHC.qdet_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:31:44.628729+00:00
-- url     : https://prove2.me/submissions/c8ab3ed6-aff7-441d-aeb4-8cf5d5a5b439

import Mathlib
import Definitions.hex_6d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockMatrixMulVecBasis
import Definitions.hex_5b.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralOperatorCommutesLineDerivative
import Definitions.hex_b5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InducedSectionZFinite
import Definitions.hex_f8.hex_45.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CommutingAlgebrasFiniteSpan
import Definitions.hex_a8.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDerivativeAdditiveStatement
import Definitions.hex_27.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieAlgebraRepDerivationMatrixStatement
import Definitions.hex_82.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DerivationsCommuteDistinctPlacesStatement
import Definitions.hex_31.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLineIsLineOfPlaceStatement
import Definitions.hex_ea.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniversalEnvelopingLineDerivativesStatement
import Definitions.hex_59.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralElementCommutesTranslatesStatement
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GelfandGeneratorMemQuantumDetStatement
import Definitions.hex_56.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonicFactorFiniteStatement
import Definitions.hex_a3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativeCentreStatement
import Definitions.hex_2d.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreGeneratedByGelfandStatement
import Definitions.hex_55.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingHyperbolicFirstStatement
import Definitions.hex_a4.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingHyperbolicSecondStatement
import Definitions.hex_d5.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingHyperbolicThird
import Definitions.hex_74.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineDerivativeBlockConjugate
import Definitions.hex_8e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentBlockTriangularNilpotentStatement
import Definitions.hex_35.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedUnip
import Definitions.hex_72.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviNormalizesUnipotentBisStatement
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MonicFactorFiniteMod
import Definitions.hex_7c.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteModuleGradedQuantumDet
import Definitions.hex_c1.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneFormSkew
import Theorems.hex_cf.hex_38.Thm_GlobalTheory_GardingVec_list_prod_mem
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
open GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.LeviHC
noncomputable section
open GlobalTheory GlobalTheory.LeviHC
open GlobalTheory.SmoothForms (gelfA)
open Formalism.REAL (GlRel qdet)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
namespace GlobalTheory.LeviHC
theorem _root_.solution {B : Type} [Ring B] [Algebra ℂ B] {m : ℕ} (X : Fin m → Fin m → B) (S : Subalgebra ℂ B)
    (hS : ∀ a b, X a b ∈ S) (u : ℂ) : qdet X u ∈ S := by
  unfold qdet Formalism.REAL.qminor
  refine S.sum_mem fun π _ => S.mul_mem (intCast_mem S _) (S.list_prod_mem fun x hx => ?_)
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
  unfold Formalism.REAL.Tm
  refine S.add_mem ?_ (hS _ _)
  split_ifs
  exacts [S.algebraMap_mem _, S.zero_mem]
end GlobalTheory.LeviHC
