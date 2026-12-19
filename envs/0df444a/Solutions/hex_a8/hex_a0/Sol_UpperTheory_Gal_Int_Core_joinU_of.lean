-- Prove2me | solution 1 for UpperTheory.Gal.Int.Core.joinU_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T14:26:39.699392+00:00
-- url     : https://prove2.me/submissions/6a29f4bf-99fc-42f3-83fc-2fbad2ef8bc6

import Mathlib
import Definitions.hex_1f.hex_1d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_CrystallineDescent_PatchOneAlt
import Definitions.hex_54.hex_96.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsSplitAtOfDegOne
import Definitions.hex_3f.hex_24.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalCodimOneStalkDvr
import Definitions.hex_1a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAlgebraicWeightDefiniteUnitaryAutRep
import Definitions.hex_e0.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CuspRepSatakeIffLocalComponentSatake
import Definitions.hex_fe.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_QuadLift
import Definitions.hex_32.hex_cc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_CrystallineDescent_JoinEndHolds
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_36.hex_e0.Thm_Formalism_FourierDecayAlt_P_MAx2_J0_Van_l2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_80.hex_89.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_hsq
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_a5.hex_f4.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hsq
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_45.hex_a0.Thm_Formalism_L2_DIV_QLocJoint_l2
import Theorems.hex_44.hex_4f.Thm_Formalism_L2_DIV_QLocTied_l2
import Theorems.hex_af.hex_35.Thm_Formalism_L2_DIV_QLocVal_l2
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_bb.hex_5b.Thm_Formalism_L2_SG_Pf_SlabCount_LeviAlg_key
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_a3.hex_da.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_x1__a3dada
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_29.hex_7e.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_a2
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d1.hex_07.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_ExpTieAlg_key
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_e2.hex_ed.Thm_Formalism_MainNotions_product_first_zeroth_parts_FreeT_key
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_bc.hex_9e.Thm_Formalism_RankGapBounds_LocalQuadraticParts_pick
import Theorems.hex_4d.hex_72.Thm_Formalism_ResultantValuation_AdjugateJacobi_key
import Theorems.hex_55.hex_01.Thm_Formalism_landauIteratedDerivatives_key
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_51.hex_83.Thm_GlobalTheory_CongEx_eventually_not_mem_l
import Theorems.hex_65.hex_2d.Thm_GlobalTheory_DRFil_crys
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_ff.hex_45.Thm_GlobalTheory_GLp_ParLabel_key
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_27.hex_ab.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CMTypeEmbeddings_IsCuspParam_unr
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_47.hex_a9.Thm_GlobalTheory_RowPar_LocWIndep_at
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_bb.hex_37.Thm_GlobalTheory_SelObstruction_IsConn_res
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_db.hex_fd.Thm_GlobalTheory_ThK_Dbl_An_unfold
import Theorems.hex_e7.hex_47.Thm_GlobalTheory_ToricDistribution_Corr_unr
import Theorems.hex_93.hex_68.Thm_GlobalTheory_TracedComatrix_key
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_9b.hex_d7.Thm_MassDataMassesW_NLev_key
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_83.hex_84.Thm_PI_OmFibreUniq_W_SdCore_key
import Theorems.hex_50.hex_30.Thm_PI_PrimeLogOverPWork_l3
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
import Theorems.hex_eb.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_key
import Theorems.hex_2c.hex_0f.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_SquareIntegrabilityOnOrbit_key
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1
import Theorems.hex_8f.hex_96.Thm_UpperTheory_Gal_TP_sphG_iff_cl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.CongL GlobalTheory.RealGal
open UpperTheory.V.Af (FrobEig algSat RepIso)
open UpperTheory.V.Af.Bc (res)
open UpperTheory.Gal.Int.Core
open UpperTheory.Gal.TP
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Int UpperTheory.Gal.Int.Core
namespace UpperTheory.Gal.Int.Core
theorem _root_.solution (h1 : OneUs) (h2 : IsoOne) (h3 : PhiPol) (h4 : AutT) (hA : Sub.SatAE) (hC : Sub.ClConj) (hS : Sub.SatPol)
    (hW : Sub.ClAway) : JoinU := by
  intro hL m hm E Ω _ _ _ _ _ _ l _ ι hF d hd hsq U hU lam hl
  obtain ⟨T, hT, hAT⟩ := h4 E m U hU
  have hsp := hF.2.2.2.1
  have hFO : FieldOK E l d := ⟨hd, hsq, hF.2.1, fun w hw => ⟨fun h => hw (hsp w h), hF.2.2.1 w⟩⟩
  have key : ∀ u v : HeightOneSpectrum (𝓞 E), ((l : ℕ) : 𝓞 E) ∈ u.asIdeal → ((l : ℕ) : 𝓞 E) ∈ v.asIdeal → Apart v u →
      ∃ r : G E Ω →* GL (Fin m) (Qbar l), Continuous r ∧ IsSSRep r ∧
        (∀ w, UsPl d w → ((l : ℕ) : 𝓞 E) ∉ w.asIdeal → ∀ B, SatU U w B → FrobEig ι r w (algSat m (normV w) B)) ∧
        ∀ w, ((l : ℕ) : 𝓞 E) ∈ w.asIdeal → Apart w u → Apart w v → ∀ B, SatU U w B →
          Sub.Cl ι r w (algSat m (normV w) B) (GlobalTheory.GalDef.jumpsOf ι lam) := by
    intro u v hu hv huv
    obtain ⟨r, hc, hs, f1, f2, f3⟩ := hL E Ω l ι m hm d hFO T hT U hAT u v hu (hsp u hu) hv (hsp v hv) huv
    refine ⟨r, hc, hs, f1, fun w hw a1 a2 B hB => (sphG_iff_cl hS ι r w B lam).1 fun c => ?_⟩
    have hD := f2 w hw a1 a2 ⟨B, hB⟩
    cases c with
    | unr => exact fun h => absurd hw h
    | dR =>
      intro P AI ht A hA O _ _ _ Bw hj
      exact ⟨(hD P AI ht A hA O Bw hj).2.1, fun τ LL' τ' hi J hJ =>
        (hD P AI ht A hA O Bw hj).2.2 τ LL' τ' hi (lam _) J (hl _) hJ⟩
    | crys => exact fun P AI ht A hA O _ _ _ Bw hj => (hD P AI ht A hA O Bw hj).1
    | phi =>
      intro P AI ht A hA O _ _ _ Bw hj g
      exact h3 E Ω A w hA _ _ g (f3 w hw a1 a2 B hB P AI ht A hA O Bw hj g)
  obtain ⟨w₁, w₂, w₃, l1, l2, l3, a12, a13, a23⟩ := hF.2.2.2.2
  obtain ⟨r, hc, hs, f1, -⟩ := key w₂ w₁ l2 l1 a12
  refine ⟨r, hc, hs, fun w B hw hB => (sphG_iff_cl hS ι r w B lam).2 ?_⟩
  by_cases hwl : ((l : ℕ) : 𝓞 E) ∈ w.asIdeal
  · have pick : ∃ u v : HeightOneSpectrum (𝓞 E), ((l : ℕ) : 𝓞 E) ∈ u.asIdeal ∧ ((l : ℕ) : 𝓞 E) ∈ v.asIdeal ∧ Apart v u ∧
        Apart w u ∧ Apart w v := by
      unfold Apart at a12 a13 a23 ⊢
      by_cases e1 : w.under (𝓞 (maximalRealSubfield E)) = w₁.under (𝓞 (maximalRealSubfield E))
      · exact ⟨w₃, w₂, l3, l2, a23, e1 ▸ a13, e1 ▸ a12⟩
      · by_cases e2 : w.under (𝓞 (maximalRealSubfield E)) = w₂.under (𝓞 (maximalRealSubfield E))
        · exact ⟨w₃, w₁, l3, l1, a13, e2 ▸ a23, e1⟩
        · exact ⟨w₂, w₁, l2, l1, a12, e2, e1⟩
    obtain ⟨u, v, hu, hv, huv, hwu, hwv⟩ := pick
    obtain ⟨s, sc, ss, g1, g2⟩ := key u v hu hv huv
    refine hC E Ω l ι m s r sc (h2 E Ω l ι m s r sc hc ss hs ?_) w _ _ (g2 w hwl hwu hwv B hB.2)
    filter_upwards [h1 E d hd, hA E m U hU, GlobalTheory.CongEx.eventually_not_mem_l E l] with x x1 x2 x3 hp
    obtain ⟨B', hB'⟩ := x2 (x1 hp).1
    exact ⟨_, g1 x (x1 hp) x3 B' hB', f1 x (x1 hp) x3 B' hB'⟩
  · exact (hW E Ω l ι m r w hwl _ _).2 (f1 w hw hwl B hB.2)
end UpperTheory.Gal.Int.Core
