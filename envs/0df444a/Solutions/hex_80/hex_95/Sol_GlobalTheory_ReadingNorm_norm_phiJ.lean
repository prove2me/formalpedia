-- Prove2me | solution 1 for GlobalTheory.ReadingNorm.norm_phiJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T10:30:08.155866+00:00
-- url     : https://prove2.me/submissions/a1245024-8c1c-4b70-a6b7-eb12d2bf2ee0

import Mathlib
import Definitions.hex_92.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JEvExists
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_9b.hex_db.Def_Formalism_LocalToGlobal_ProjectiveLattices_HasDataCondition
import Definitions.hex_19.hex_17.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecCond
import Definitions.hex_22.hex_b1.Def_Formalism_LocalToGlobal_ProjectiveLattices_ParCanon
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_59.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DsExistsOfDiscreteSeriesExists_0140fb83f6ff0c4c
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_f4.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AestronglyMeasurableQuotMeasureIffLift
import Definitions.hex_c7.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_VolPairExAndFinVol
import Definitions.hex_6f.hex_61.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffDerivSnoc
import Definitions.hex_bc.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_FamilyMassVolumeIdentityOfClassDecomp
import Definitions.hex_c9.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainIntegralMulRight
import Definitions.hex_92.hex_38.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QuotMeasureEqSmul
import Theorems.hex_a6.hex_00.Thm_Formalism_L2_PjFree_lieFac_pos
import Theorems.hex_26.hex_7f.Thm_Formalism_L2_Pj_CoreJ_phiJ_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_92.hex_76.Thm_Formalism_L2_Pj_lieFac_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.Pj Formalism.IndefR.FWT ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.RealGeo
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ReadingNorm
variable {D : D7}
namespace GlobalTheory.ReadingNorm
theorem _root_.solution (T : CoreJ D) (hL : LawsJ T) {j : ℕ} (hj : InR D j) (w : WeightFamilies.Wt D j)
    {σ : T.Q.c.F →+* ℂ} (hg : GoodEmb T.Q.c σ) (f : T.cuspA j (wtA w) w.n) :
    ∀ g, ‖T.phiJ j σ (wtA w) (f : T.R j) g‖ = lieFac (T.Q.Dw j) (xiR D) (wtA w) *
      ‖adel (T.V j σ) (T.dict j σ) (T.mu j σ) (rdU (T.U j σ) f) g‖ := by
  intro g
  rw [CoreJ.phiJ_apply, norm_mul, hL.cUnit j hj σ hg, one_mul, Core.phiAd, Pi.smul_apply, norm_smul,
    Complex.norm_real, Real.norm_of_nonneg (lieFac_pos _ _ _).le]
end GlobalTheory.ReadingNorm
