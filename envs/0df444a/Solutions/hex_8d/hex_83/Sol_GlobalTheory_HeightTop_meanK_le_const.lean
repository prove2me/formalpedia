-- Prove2me | solution 1 for GlobalTheory.HeightTop.meanK_le_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:44:49.533703+00:00
-- url     : https://prove2.me/submissions/4e23b41a-5c63-46a0-abf3-d05e11a2ce97

import Mathlib
import Definitions.hex_c0.hex_9b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegXInst
import Definitions.hex_c1.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLocInst
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocRingPf
import Definitions.hex_f2.hex_4a.Def_Formalism_LocalToGlobal_ProjectiveLattices_TieInst
import Definitions.hex_8c.hex_87.Def_Formalism_LocalToGlobal_ProjectiveLattices_RealPtPf
import Definitions.hex_46.hex_91.Def_Formalism_LocalToGlobal_ProjectiveLattices_HtXfer
import Definitions.hex_6d.hex_ce.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompTie
import Definitions.hex_df.hex_11.Def_Formalism_LocalToGlobal_ProjectiveLattices_AxHInst
import Definitions.hex_05.hex_2d.Def_Formalism_LocalToGlobal_ProjectiveLattices_SupNDataOfNonneg
import Definitions.hex_ee.hex_92.Def_Formalism_LocalToGlobal_ProjectiveLattices_CombAlgOfCombBound
import Definitions.hex_fa.hex_35.Def_Formalism_LocalToGlobal_ProjectiveLattices_ProdInLatPf
import Definitions.hex_eb.hex_29.Def_Formalism_LocalToGlobal_ProjectiveLattices_FreeBridge
import Definitions.hex_d9.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_SumSingleEmbeddingExtendLe
import Definitions.hex_d2.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_KapDivFinStLocDataOf
import Definitions.hex_b5.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameNormConjugatePointsEqPointwise
import Definitions.hex_0c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NotGoodConj
import Definitions.hex_59.hex_90.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_SupBddAndSupREqSupN
import Definitions.hex_99.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LawBddDataOf
import Definitions.hex_dc.hex_42.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameNormsContinuousAlongEmbeddingFamiliesStatement
import Definitions.hex_f4.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_NrmContPf
import Definitions.hex_6d.hex_82.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RamOverZRealPos
import Definitions.hex_73.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsUnitOfVVEqZero
import Definitions.hex_64.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SupCLeISupGeneric
import Definitions.hex_b4.hex_81.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LengthsAtPrimesLeFunctionFieldDataOfCurveStatement
import Definitions.hex_e3.hex_14.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OrdersAuxiliaryFormAtPrimesEqFunctionFieldStatement
import Definitions.hex_38.hex_17.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotRestrDensityRescale
import Definitions.hex_46.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHold
import Definitions.hex_ca.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsCBaseValAtCx
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NumericalConsequencesOfPins
import Definitions.hex_5e.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_IndependentDifferentialsRatiosOfTrdegValues
import Definitions.hex_6a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ChosenFormsRestrictBasisFunctionField
import Definitions.hex_1c.hex_41.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HeightInequalitiesIndefiniteLiftIndex
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 4000000
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.T0 (meanK PT)
open GlobalTheory GlobalTheory.HeightTop
namespace GlobalTheory.HeightTop
theorem _root_.solution {K : Type} [Field K] [NumberField K] {F : (K →+* ℂ) → ℝ} {b : ℝ} (h : ∀ sg, F sg ≤ b) :
    meanK F ≤ b := by
  unfold meanK
  have hn : (0 : ℝ) < Fintype.card (K →+* ℂ) := by
    rw [NumberField.Embeddings.card]; exact_mod_cast Module.finrank_pos
  rw [div_le_iff₀ hn]
  calc ∑ sg, F sg ≤ ∑ _sg : K →+* ℂ, b := Finset.sum_le_sum fun sg _ => h sg
    _ = b * Fintype.card (K →+* ℂ) := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
end GlobalTheory.HeightTop
