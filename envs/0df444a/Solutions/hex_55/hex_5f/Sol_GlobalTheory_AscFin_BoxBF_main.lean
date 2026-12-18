-- Prove2me | solution 1 for GlobalTheory.AscFin.BoxBF.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T03:55:20.976787+00:00
-- url     : https://prove2.me/submissions/c01971e1-8f37-4bc6-b501-87a1d46b7957

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_91.hex_20.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselStepCoreComponentMemDepthLatticeGridCoreStatement
import Definitions.hex_2d.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselStepLineComponentEqKappaLatticePointStatement
import Definitions.hex_05.hex_94.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LinkedLineHomTransportLatticeVacuaStatement
import Definitions.hex_23.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BoxDepthDataMulLineVacuaBesselLevel
import Theorems.hex_e9.hex_4a.Thm_GlobalTheory_AscFin_BoxBF_isHalf_mul
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_3d.hex_8b.Thm_Formalism_FourierDecayAlt_P_B1_core
import Theorems.hex_f6.hex_f7.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_core
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_a9.hex_99.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_core
import Theorems.hex_77.hex_c8.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_core
import Theorems.hex_b8.hex_1d.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_core
import Theorems.hex_69.hex_eb.Thm_Formalism_FourierDecayAlt_P_Fr5_core
import Theorems.hex_93.hex_71.Thm_Formalism_FourierDecayAlt_P_G9_core
import Theorems.hex_34.hex_9c.Thm_Formalism_FourierDecayAlt_P_HenselRootsBounded_core
import Theorems.hex_3c.hex_85.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_B_core
import Theorems.hex_b0.hex_33.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_core
import Theorems.hex_75.hex_56.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_Adic_core
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_1b.hex_00.Thm_Formalism_FourierDecayAlt_P_NthRootMeasurability_core
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_ef.hex_91.Thm_Formalism_FourierDecayAlt_P_ScalarCastIdentities_core
import Theorems.hex_1c.hex_c0.Thm_Formalism_FourierDecayAlt_P_StrictBoxOrder_core
import Theorems.hex_67.hex_27.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_core
import Theorems.hex_c6.hex_0f.Thm_Formalism_GM_leadingTermLemmas_core
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_1f.hex_d7.Thm_Formalism_IndefR_LatticeTransfer_core
import Theorems.hex_75.hex_0b.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Branch_core
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_fe.hex_f9.Thm_Formalism_L2_SG_Pf_LatDictZ_Z0_SGC_core
import Theorems.hex_82.hex_41.Thm_Formalism_L2_SG_Pf_VanishNConj_core
import Theorems.hex_87.hex_34.Thm_Formalism_L2_Th1_B_Det_core
import Theorems.hex_5a.hex_39.Thm_Formalism_L2_Th1_F_EtaEis_core
import Theorems.hex_e4.hex_f4.Thm_Formalism_L2_Th1_F_ThreeTermRelation_core
import Theorems.hex_4c.hex_dc.Thm_Formalism_MainNotions_BridgeLemma_TfFacts_core
import Theorems.hex_06.hex_0e.Thm_Formalism_MainNotions_G_symbolGeneratorData_core
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_8e.hex_21.Thm_Formalism_NG_QuotientPowerLengths_core
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_f6.hex_cd.Thm_Formalism_NormUnitaryCountingLemmas_H1OnPoints_core
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_23.hex_1a.Thm_Formalism_TruncatedSeriesCounting_TruncatedSeriesCountingIdentities_DetPolyCore_core
import Theorems.hex_86.hex_53.Thm_GlobalTheory_AbsFubini_core
import Theorems.hex_ff.hex_4b.Thm_GlobalTheory_AscInh_isHalf_mul
import Theorems.hex_c2.hex_4f.Thm_GlobalTheory_CoefInteg_core
import Theorems.hex_96.hex_90.Thm_GlobalTheory_Eis_Conv_core
import Theorems.hex_3e.hex_d6.Thm_GlobalTheory_HalfAverage_isHalf_mul
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_e2.hex_a3.Thm_GlobalTheory_InertChar_core
import Theorems.hex_13.hex_98.Thm_GlobalTheory_InertDoubleCoset_core
import Theorems.hex_4e.hex_f1.Thm_GlobalTheory_InertSign_core
import Theorems.hex_69.hex_ac.Thm_GlobalTheory_IsoCompl_core
import Theorems.hex_c9.hex_9a.Thm_GlobalTheory_MixModel_OrthDec_heisO_boxS
import Theorems.hex_8b.hex_5e.Thm_GlobalTheory_MixModel_OrthDec_isThetaFunO_boxS
import Theorems.hex_75.hex_84.Thm_GlobalTheory_QuadSymbol_NormIndex_core
import Theorems.hex_67.hex_1c.Thm_GlobalTheory_SectionRingIso_core
import Theorems.hex_55.hex_58.Thm_GlobalTheory_T_besselStep_coreComponent_mem_depthLatticeGridCore
import Theorems.hex_5b.hex_32.Thm_GlobalTheory_T_besselStep_lineComponent_eq_kappa_lattice_point
import Theorems.hex_0b.hex_b1.Thm_GlobalTheory_T_linked_line_hom_transport_lattice_vacua
import Theorems.hex_cc.hex_36.Thm_GlobalTheory_TwFour_core
import Theorems.hex_e8.hex_3a.Thm_GlobalTheory_UnRep_WeakApprox_core
import Theorems.hex_c9.hex_b1.Thm_GlobalTheory_VecProd_core
import Theorems.hex_96.hex_b4.Thm_LocBasisPlaceWork_core
import Theorems.hex_ef.hex_88.Thm_PI_ScalarPairDr_W_core
import Theorems.hex_3f.hex_0c.Thm_PI_TwistedEisensteinNonvanishing_W_core
import Theorems.hex_98.hex_e8.Thm_PI_UnitaryGroupMassFormula_IdCellInSW_core
import Theorems.hex_db.hex_55.Thm_PI_UnitaryGroupMassFormula_SDiffGram_core
import Theorems.hex_55.hex_75.Thm_PsiCondAllPf_core


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open GlobalTheory GlobalTheory.AscFin GlobalTheory.AscFin.BoxBF
namespace GlobalTheory.AscFin.BoxBF
theorem _root_.solution : OnStd fun {D} _ _ {sc} {G} W F => ∀ ρ (h : 2 * ρ + 2 ≤ D.R.m), ∀ Ξ₁ Ξ₂, VacG W.ψ _ _ (latCore G (2 * ρ + 1)) Ξ₁ → IsThetaFunO W.ψ _ _ Ξ₂ →
    VacG W.ψ _ _ (lineLat F ρ) (fun w => star (Ξ₂ ((F.lnk ρ).κ _ w))) → VacG W.ψ _ _ (pcBF W F ρ h).Γ₀ ((F.oB ρ h).boxS _ Ξ₁ Ξ₂) := by
  intro D hq T L μ0 hL sc G W M hM F hF ρ h Ξ₁ Ξ₂ h1 h2 h3
  have hn : ∀ x, ‖W.ψ x‖ = 1 := W.ψ_std.1.2.1
  refine ⟨(F.oB ρ h).isThetaFunO_boxS h1.1 h2, ?_, ?_⟩
  · intro u hu
    obtain ⟨w, hw, hw'⟩ := GlobalTheory.T.besselStep_lineComponent_eq_kappa_lattice_point D hq T L μ0 hL sc G W M hM F hF ρ h u hu
    rw [OrthDec.heisO_boxS, map_nsmul, Prod.smul_fst, Prod.smul_snd,
      h1.2.1 _ (GlobalTheory.T.besselStep_coreComponent_mem_depthLatticeGridCore D hq T L μ0 hL sc G W M hM F hF ρ h u hu), hw',
      (GlobalTheory.T.linked_line_hom_transport_lattice_vacua D W.ψ hn _ _ _ _ (F.line ρ) (F.lnk ρ) _ Ξ₂ h3.2 w hw).1]
  · intro e he u hu hh
    obtain ⟨w, hw, hw'⟩ := GlobalTheory.T.besselStep_lineComponent_eq_kappa_lattice_point D hq T L μ0 hL sc G W M hM F hF ρ h u hu
    have ha : IsHalf e ((F.oB ρ h).resS (G.V (.core (2 * ρ + 1))) u).1 := isHalf_mul hh _
    have hb : IsHalf e ((F.oB ρ h).resS (G.V (.core (2 * ρ + 1))) u).2 := isHalf_mul hh _
    rw [OrthDec.heisO_boxS, h1.2.2 e he _ (GlobalTheory.T.besselStep_coreComponent_mem_depthLatticeGridCore D hq T L μ0 hL sc G W M hM F hF ρ h u hu) ha, hw']
    rw [hw'] at hb
    rw [(GlobalTheory.T.linked_line_hom_transport_lattice_vacua D W.ψ hn _ _ _ _ (F.line ρ) (F.lnk ρ) _ Ξ₂ h3.2 w hw).2 e he hb]
end GlobalTheory.AscFin.BoxBF
