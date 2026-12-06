-- Prove2me | solution 1 for GlobalTheory.HeightDefinite.ord_nonneg_of_regP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:27:59.867719+00:00
-- url     : https://prove2.me/submissions/103c32fb-fb1d-49f0-902e-6dbf8e972356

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
import Definitions.hex_99.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LawBddDataOf
import Definitions.hex_ad.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeightZZeroEqTwoSmulSubSelf
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_c7.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExtendByZeroConstMul
import Definitions.hex_1c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NumericalConsequencesOfPins
import Definitions.hex_46.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHold
import Definitions.hex_ca.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsCBaseValAtCx
import Definitions.hex_d2.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_KapDivFinStLocDataOf
import Definitions.hex_0c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_NotGoodConj
import Definitions.hex_b5.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameNormConjugatePointsEqPointwise
import Definitions.hex_1b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_FrameNormsContinuousAlongEmbeddingFamilies
import Definitions.hex_59.hex_90.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_SupBddAndSupREqSupN
import Definitions.hex_03.hex_44.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsReadingDensKNrmTieU
import Definitions.hex_6d.hex_82.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_RamOverZRealPos
import Definitions.hex_5e.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_IndependentDifferentialsRatiosOfTrdegValues
import Definitions.hex_2b.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OrdTiesOfPins
import Definitions.hex_b4.hex_81.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_LengthsAtPrimesLeFunctionFieldDataOfCurveStatement
import Definitions.hex_16.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ChosenFormsRestrictBasisFunctionField
import Definitions.hex_1c.hex_72.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HeightInequalityDefiniteLiftIndex
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_b1.hex_ef.Thm_Formalism_L2_PjFree_cusp_le_sec
import Theorems.hex_35.hex_92.Thm_Formalism_L2_Pj_cusp_le_sec
import Theorems.hex_fd.hex_ed.Thm_Formalism_L2_Pj_extVal_unit_zero
import Theorems.hex_b6.hex_be.Thm_Formalism_L2_Pj_ramIdx_nonneg
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_1e.hex_df.Thm_GlobalTheory_TrivSubscheme_TrivOver_triv
import Theorems.hex_98.hex_bb.Thm_GlobalTheory_UT_SymFrame_GRep_triv
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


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
open GlobalTheory GlobalTheory.HeightDefinite
open ReciprocityTheory.ChartRestriction.G.T0
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} [Fintype (Comp Xo c)]
  (h : GenFrEx Xo c) (δ : ∀ Z : Comp Xo c, AddValuation (Om Z) (WithTop ℤ) → Ix Dw → ℤ)
namespace GlobalTheory.HeightDefinite
theorem _root_.solution {rU : ℕ} {U : ∀ σ : c.F →+* ℂ, Unf Xo c σ rU} (hreg : regular₂ Xo c U)
    (hT : OrdTie h δ (trivialClassCondition Xo c) (fun _ => Unit) (fun _ _ _ _ _ => True)) (hTQ : OrdTieQ h δ)
    {a : (E →+* ℂ) × ℕ → ℕ} {n : ℕ} (hdom : Dom a n) {F : Rul Xo c} (hFC : F ∈ cusp Xo c U a n) (hF : IntAlg F)
    {Z : Comp Xo c} {v : AddValuation (Om Z) (WithTop ℤ)} (hd : IsNormDiscrete v)
    (hv : (∃ la, IsOver (K := c.F) v la) ∨ IsTrivOn c.F v) (hne : evC h Z F ≠ 0) :
    0 ≤ ordC (δ Z v) v (wtZ a n) (valC h a n F Z) := by
  have hFs := cusp_le_sec Xo c U a n hFC
  have hR := hreg.1.1 ⟨(a, n), hdom⟩ ⟨F, hFC⟩ fun la y => hF la y.1 y.2
  have key : (0 : EReal) ≤ (((ordC (δ Z v) v (wtZ a n) (valC h a n F Z) : ℤ) : ℝ) : EReal) := by
    rcases hv with ⟨la, ho⟩ | ht
    · obtain ⟨y, hy⟩ := hT Z v la hd ho
      rw [hy a n F hFs hne]
      exact mul_nonneg (by exact_mod_cast ramIdx_nonneg ho) (hR.1 la ⟨vAtV y, y, rfl⟩)
    · obtain ⟨q, hq⟩ := hTQ Z v hd ht
      rw [hq a n F hFs hne]
      have hqT : (fun f => ordQ Xo c q f) ∈ trivSet Xo c := by
        refine ⟨q.T, q.ι, q.y, fun a ha => ?_, rfl⟩
        obtain ⟨u, hu⟩ := q.triv a ha
        rw [← hu]
        exact extVal_unit_zero q.T u
      exact hR.2 ⟨_, hqT⟩
  exact_mod_cast key
end GlobalTheory.HeightDefinite
