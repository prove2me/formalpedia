-- Prove2me | solution 1 for GlobalTheory.CentreCusp.cong_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T23:33:55.189871+00:00
-- url     : https://prove2.me/submissions/d1dd9ecd-23f5-4df5-ada9-c22286bd14b1

import Mathlib
import Definitions.hex_1d.hex_49.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesesX
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_e2.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WellChosen
import Definitions.hex_5b.hex_d7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__SiegelToroidalIntegral_e42d91fa8fb07a06
import Definitions.hex_e7.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenRatios
import Definitions.hex_70.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormNegCmConstantEqAtAllEmbeddings
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_70.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulEqOfGenericUniqueComplexPoint
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_97.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MulSmulIdemMem
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHomogeneousCompIdeal
import Definitions.hex_ff.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCuspCentre
import Definitions.hex_08.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FramesOnEqModel
import Definitions.hex_2c.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormsComponentFiniteDimensionalAndSpanned
import Definitions.hex_a7.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCuspFormPairQuotientHorizontalGeneratorStatement
import Definitions.hex_62.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionQuotientOfContinuousReadingStatement
import Definitions.hex_47.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOnReadingIntegerExponentSectionStatement
import Definitions.hex_96.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecZEqZeroOfGenVal
import Definitions.hex_79.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingSectionsFiniteType
import Definitions.hex_13.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTwSecOfConst
import Definitions.hex_76.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdConjDifferentEqZero
import Definitions.hex_59.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HorizontalGeneratorZpowMulCuspFormMemSpan
import Definitions.hex_f0.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_IndicatorMemSSAndDomSpan
import Definitions.hex_87.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexUniformizationLawsOfGoodDeepCover
import Definitions.hex_6a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuliLawsOfPrincipalLevelFieldOfDefinition
import Definitions.hex_20.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodCoverComponentExtendsToRankOneCuspData
import Definitions.hex_c2.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrincipalCongruenceBackTriangularFrame
import Definitions.hex_cb.hex_37.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_RealPlaceEmbeddings
import Definitions.hex_21.hex_53.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GGConn
import Definitions.hex_c1.hex_cf.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_DivStatementPfLA
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_92.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightPositivityPrincipalisation
import Theorems.hex_40.hex_db.Thm_GlobalTheory_CentreCusp_six_le_rank
import Theorems.hex_b2.hex_bf.Thm_GlobalTheory_CentreCusp_mem_of_cong
import Theorems.hex_35.hex_f6.Thm_GlobalTheory_CentreCusp_lact_inv_rmul
import Theorems.hex_38.hex_ef.Thm_Formalism_HC_Der_Rd_abel
import Theorems.hex_63.hex_4d.Thm_Formalism_L2_PjFree_isUnf_ofPj
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d5.hex_48.Thm_GlobalTheory_AnalyticHom_val_mul
import Theorems.hex_8b.hex_dc.Thm_GlobalTheory_AnalyticHom_val_one
import Theorems.hex_1e.hex_62.Thm_GlobalTheory_CompBij_frames_nonempty
import Theorems.hex_8e.hex_b6.Thm_GlobalTheory_CongrOrbit_exists_congr_back
import Theorems.hex_33.hex_cd.Thm_GlobalTheory_FlagMod_FlagCover_val_mul
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_48.hex_a4.Thm_GlobalTheory_LevelTied_mem_of_cong
import Theorems.hex_a1.hex_49.Thm_GlobalTheory_ProjVar_Var_val_mul
import Theorems.hex_d5.hex_97.Thm_GlobalTheory_PullIso_val_mul
import Theorems.hex_86.hex_d3.Thm_GlobalTheory_SW_HAct_mul_mem
import Theorems.hex_e3.hex_86.Thm_GlobalTheory_SW_RecSum_mem_of_cong
import Theorems.hex_74.hex_ee.Thm_GlobalTheory_ShFam_FinalTheorems_unf
import Theorems.hex_a3.hex_46.Thm_GlobalTheory_ShFam_UnfFam_unf
import Theorems.hex_8c.hex_aa.Thm_GlobalTheory_Up_IsPole_rmul
import Theorems.hex_67.hex_72.Thm_GlobalTheory_WeilExp_val_mul
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.CentreCusp
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.FlatLine
  GlobalTheory.CompHt GlobalTheory.FlatCore
open GlobalTheory.CovTop GlobalTheory.PrincCore Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : CoreJ D} {j : ℕ} {Y : Deep T.toCore j} {e : ℕ} {o : ℝ}
namespace GlobalTheory.CentreCusp
theorem _root_.solution (hT : LawsJ T) (hG : Y.Good e o) {σ : Y.d.c₂.F →+* ℂ} (hσ : GoodEmb Y.d.c₂ σ) (k : (Y.U σ).Comp)
    (γ : GL (Fin D.R.r) D.host.E) (hγ : γ ∈ ((Y.U σ).X k).Γ) : ∀ u ∈ ((Y.U σ).X k).Λ, ∃ y ∈ ((Y.U σ).X k).Λ,
      Matrix.mulVec (γ : Matrix (Fin D.R.r) (Fin D.R.r) D.host.E) u - u = (Y.d.l₂.M : D.host.E) • y := by
  have hr : 1 ≤ D.R.r := by have := six_le_rank D; omega
  obtain ⟨x0, hx0⟩ := GlobalTheory.CompBij.frames_nonempty ((Y.U σ).X k)
  obtain ⟨η, hηU, hηc, b, hb, hx⟩ := GlobalTheory.CongrOrbit.exists_congr_back _ _ _ _ _ _ _ _ (Formalism.L2.PjFree.Unf.ofPj (Y.U σ)) hσ
    ((Formalism.L2.PjFree.isUnf_ofPj _).2 (hG.unf σ hσ)) hG.lev.2 hr k γ hγ x0 hx0
  have hηΓ : η ∈ ((Y.U σ).X k).Γ := mem_of_cong hT hG hσ k η hηU hηc
  have hmem : (η * γ)⁻¹ ∈ ((Y.U σ).X k).Γ := inv_mem (mul_mem hηΓ hγ)
  have hfix : lact (η * γ)⁻¹ x0 = rmul x0 b := by
    calc lact (η * γ)⁻¹ x0 = lact (η * γ)⁻¹ (rmul (lact η (lact γ x0)) b) := congrArg _ hx
      _ = rmul x0 b := lact_inv_rmul η γ x0 b
  have h1 := ((Y.U σ).X k).Γ_free _ hmem x0 hx0 b hb hfix
  have hγη : γ = η⁻¹ := by
    rw [inv_eq_one] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have hγU := ((Y.U σ).X k).Γ_stab γ hγ
  intro u hu
  obtain ⟨y, hy, he⟩ := hηc (Matrix.mulVec (γ : Matrix (Fin D.R.r) (Fin D.R.r) D.host.E) u) ((hγU.2 u).1 hu)
  have hηγ : Matrix.mulVec (η : Matrix (Fin D.R.r) (Fin D.R.r) D.host.E)
      (Matrix.mulVec (γ : Matrix (Fin D.R.r) (Fin D.R.r) D.host.E) u) = u := by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, hγη, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  refine ⟨-y, ((Y.U σ).X k).Λ.neg_mem hy, ?_⟩
  rw [hηγ] at he
  rw [smul_neg, ← he]
  abel
end GlobalTheory.CentreCusp
