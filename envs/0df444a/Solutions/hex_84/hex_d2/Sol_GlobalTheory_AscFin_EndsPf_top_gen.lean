-- Prove2me | solution 1 for GlobalTheory.AscFin.EndsPf.top_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T10:39:37.780753+00:00
-- url     : https://prove2.me/submissions/d0221f65-15cd-4450-92ea-c3f0ee820843

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_ce.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FlagUnipotentBesselCharacterLaws
import Definitions.hex_bd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsWeilDatumAnisotropicKernelPair
import Definitions.hex_a9.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesPerHaarScale
import Definitions.hex_ce.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StandardAuxiliaryFramesFitGridEnds
import Theorems.hex_16.hex_9e.Thm_GlobalTheory_AscFin_EndsPf_flag_eq
import Theorems.hex_23.hex_ee.Thm_GlobalTheory_AscFin_EndsPf_emb_eq
import Theorems.hex_76.hex_2a.Thm_GlobalTheory_AscFin_EndsPf_psi_eq
import Theorems.hex_0e.hex_e8.Thm_GlobalTheory_AscFin_EndsPf_per_conj
import Theorems.hex_dd.hex_39.Thm_GlobalTheory_AscFin_EndsPf_scale_top
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_3d.hex_8b.Thm_Formalism_FourierDecayAlt_P_B1_core
import Theorems.hex_82.hex_3b.Thm_Formalism_FourierDecayAlt_P_B2x3_emb_eq
import Theorems.hex_f6.hex_f7.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_core
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_a9.hex_99.Thm_Formalism_FourierDecayAlt_P_Dx1_Rel_core
import Theorems.hex_77.hex_c8.Thm_Formalism_FourierDecayAlt_P_Dx2_SL_core
import Theorems.hex_b8.hex_1d.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_core
import Theorems.hex_2f.hex_00.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_psi_eq
import Theorems.hex_69.hex_eb.Thm_Formalism_FourierDecayAlt_P_Fr5_core
import Theorems.hex_93.hex_71.Thm_Formalism_FourierDecayAlt_P_G9_core
import Theorems.hex_34.hex_9c.Thm_Formalism_FourierDecayAlt_P_HenselRootsBounded_core
import Theorems.hex_3c.hex_85.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_B_core
import Theorems.hex_b0.hex_33.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_core
import Theorems.hex_75.hex_56.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_Adic_core
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_82.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx4_top
import Theorems.hex_1b.hex_00.Thm_Formalism_FourierDecayAlt_P_NthRootMeasurability_core
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_ef.hex_91.Thm_Formalism_FourierDecayAlt_P_ScalarCastIdentities_core
import Theorems.hex_1c.hex_c0.Thm_Formalism_FourierDecayAlt_P_StrictBoxOrder_core
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_67.hex_27.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_core
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_75.hex_0b.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Branch_core
import Theorems.hex_d7.hex_18.Thm_Formalism_L2_Col_Fields_Ok_core
import Theorems.hex_da.hex_73.Thm_Formalism_L2_Host_Frame_emb_eq
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_4c.hex_dc.Thm_Formalism_MainNotions_BridgeLemma_TfFacts_core
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_f6.hex_cd.Thm_Formalism_NormUnitaryCountingLemmas_H1OnPoints_core
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_1f.hex_c7.Thm_GlobalTheory_FinWeilO_IsLatRep_unit
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_94.hex_d7.Thm_GlobalTheory_FunObj_Bplus_eq
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_7f.hex_a4.Thm_GlobalTheory_HeckeParts_CentralRel_top
import Theorems.hex_e2.hex_a3.Thm_GlobalTheory_InertChar_core
import Theorems.hex_13.hex_98.Thm_GlobalTheory_InertDoubleCoset_core
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_75.hex_84.Thm_GlobalTheory_QuadSymbol_NormIndex_core
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_67.hex_1c.Thm_GlobalTheory_SectionRingIso_core
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_e8.hex_3a.Thm_GlobalTheory_UnRep_WeakApprox_core
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open GlobalTheory GlobalTheory.AscFin GlobalTheory.AscFin.EndsPf
namespace GlobalTheory.AscFin.EndsPf
theorem _root_.solution {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} (W : G.Weil) (M : GlobalTheory.FunObj.Vol G)
    (hM : M.IsRow) (i ρ : ℕ) (hi : i = D.R.m) (hρ : 2 * ρ + 2 = i) (h1 : 1 ≤ i) (h2 : i ≤ D.R.m) {V₀ Lz : HSp D}
    (d : HypDec (G.V (.grid i 0)) V₀ ρ) (o : OrthDec V₀ (G.V (.core i)) Lz) (ζ : Fin Lz.rank → D.host.E)
    (hd : IsAuxiliaryVectorWittDec (G.colDec i h1 h2) d)
    (ha : d.i₀ * o.iA = frameMat _ _ (G.colDec i h1 h2).ι)
    (hz : (d.i₀ * o.iB) *ᵥ ζ = (-D.host.xi0) ^ (ρ + 1) • fun k => (G.colDec i h1 h2).a k ⟨ρ, by omega⟩)
    (vA : GlobalTheory.Unf.Vol (G.V (.core i))) (vN : VolN d) (φ : ∀ i, Fn G (.core i)) (f : ∀ i, Fn G (.grid i 0))
    (hφ : RapidDec _ (φ D.R.m)) (hf : RapidDec _ (f D.R.m))
    (hne : besPer W.ψ 1 d o ζ vA.μ vA.𝓕 vN.ν vN.𝓝 (star (φ i)) (star (f i)) ≠ 0) :
    Bplus W M (φ D.R.m) (f D.R.m) ≠ 0 := by
  subst hi
  obtain rfl : ρ = (D.R.m - 2) / 2 := by omega
  have hN := flag_eq h1 h2 d hd
  have hE := emb_eq h1 h2 d o ha
  have hψ := psi_eq W h1 h2 d o ζ hd hz
  obtain ⟨r, hr, hrr⟩ := scale_top W M hM vA (GlobalTheory.RowChain.trMeas hN vN.ν) (GlobalTheory.RowChain.trSet hN vN.𝓝)
    (GlobalTheory.RowChain.isUnit_trans hN _ _ vN.unit) (φ D.R.m) (f D.R.m) hφ hf
  intro hB
  apply hne
  have hb : GlobalTheory.Per.besPer W.ψ G.besTop (M.ν (.top 0)) (M.fd (.top 0)) M.νN M.fdN (embTop G)
      (star (φ D.R.m)) (f D.R.m) = 0 :=
    (Bplus_eq W M (φ D.R.m) (f D.R.m)).symm.trans hB
  have hrr' : GlobalTheory.Per.besPer W.ψ G.besTop (toTop vA).μ (toTop vA).𝓕 (GlobalTheory.RowChain.trMeas hN vN.ν) (GlobalTheory.RowChain.trSet hN vN.𝓝)
      (embTop G) (star (φ D.R.m)) (f D.R.m) = 0 := by
    rw [hrr, hb, mul_zero]
  rw [per_conj W d o ζ hN hE hψ vA.μ vA.𝓕 vN.ν vN.𝓝 (φ D.R.m) (f D.R.m)]
  exact (congrArg (starRingEnd ℂ) hrr').trans (map_zero _)
end GlobalTheory.AscFin.EndsPf
