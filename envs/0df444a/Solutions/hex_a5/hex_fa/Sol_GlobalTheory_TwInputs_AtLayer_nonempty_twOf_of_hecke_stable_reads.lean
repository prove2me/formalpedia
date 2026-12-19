-- Prove2me | solution 1 for GlobalTheory.TwInputs.AtLayer.nonempty_twOf_of_hecke_stable_reads
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T23:12:51.772257+00:00
-- url     : https://prove2.me/submissions/0e46c000-cc28-4583-a57c-8a9218f543ed

import Definitions.hex_09.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistOfCuspParams
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_c9.hex_4e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_NormChoiceOfExtension
import Definitions.hex_88.hex_42.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_RootsOfUnityRingLeWittIntegers
import Definitions.hex_d9.hex_55.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_GalSide
import Definitions.hex_c2.hex_4d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_TwJoin
import Definitions.hex_50.hex_cd.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_HkOfBuilt
import Definitions.hex_fe.hex_7e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_HeckeOpen
import Definitions.hex_55.hex_ef.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_RingSpecNormalisedCharacterEq
import Definitions.hex_3a.hex_a5.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_NGalTied
import Definitions.hex_d9.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CGTrueT
import Definitions.hex_6f.hex_50.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_IsRecTOfIsRec
import Definitions.hex_30.hex_15.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_NonemptyTwOf
import Theorems.hex_3a.hex_91.Thm_GlobalTheory_TwInputs_AtLayer_exists_frob_unit_and_hkF_zero_eq_of_built
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_e5.hex_23.Thm_Formalism_FourierDecayAlt_P_GeometricRayBounds_nexp
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_30.hex_e9.Thm_Formalism_FourierDecayAlt_P_NFRadRedS_wd
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_e0.hex_b4.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_r2
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_da.hex_a8.Thm_GlobalTheory_Fc_Row0_row
import Theorems.hex_09.hex_35.Thm_GlobalTheory_Fc_RowE_row
import Theorems.hex_fb.hex_05.Thm_GlobalTheory_FieldBCModel_wd
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_68.hex_1f.Thm_GlobalTheory_HeckeParts_exists_hecke
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_c8.hex_9b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RationalHeckeScalars_RationalHeckeAt_row
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex
import Theorems.hex_0a.hex_59.Thm_GlobalTheory_LevelPlaces_places
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam
import Theorems.hex_67.hex_b3.Thm_GlobalTheory_NRows_Inputs_ser
import Theorems.hex_3a.hex_7a.Thm_GlobalTheory_PartDims_places
import Theorems.hex_04.hex_4c.Thm_GlobalTheory_RepsObj_row
import Theorems.hex_a8.hex_37.Thm_GlobalTheory_TwInputs_AtLayer_exists_hecke
import Theorems.hex_40.hex_eb.Thm_GlobalTheory_TwInputs_JoinModel_base_of_untw
import Theorems.hex_b7.hex_9b.Thm_GlobalTheory_TwInputs_JoinModel_embB_hk_commute_and_hEig_zero_of_built
import Theorems.hex_51.hex_b3.Thm_P2M_Formalism_BasicNotions_Examples__NZ_wd_c2435b3d2677
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_89.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_cg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open GlobalTheory GlobalTheory.TwInputs GlobalTheory.TwInputs.AtLayer
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.NX
  NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Col2 GlobalTheory.HeightCounting GlobalTheory.SeriesTie GlobalTheory.TwInputs.JoinModel
open Formalism.MainNotions.IntegralHeckeForms (HkIdx)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
variable {hL : _root_.UpperTheory.Zero.LLC.RecTExists} {K : Ctx} {B : Base} {f : Fr B.toPre} {T : TwDat B} {w : ColW B f T} {Z : w.Lt}
  {Wt : Set B.places.Pl} {p0 : BaseLevelRowSide (w.D Z)} {t : RowsT K w Z Wt p0} {nch : NChoice (w.D Z)} {n : NchT w Z Wt nch}
  {xd : ThData (w.D Z)} {c : _root_.GlobalTheory.Mem.Top.Bl.NormChoiceCore hL t n}
namespace GlobalTheory.TwInputs.AtLayer
theorem _root_.solution {hH hV hs} (e : _root_.GlobalTheory.HeightCounting.defaultExtension hL K B f T w Z Wt p0 t nch n xd c) (hF : FieldOk (realOf t hH hV hs))
    (hG : ∃ G : _root_.GlobalTheory.TwInputs.GalSideAlt (w.st Z).toD7, G.cf = TC.cf w.I w.l Z ∧ G.lam.C = TC.cf w.I w.l Z ∧ Nonempty (_root_.GlobalTheory.HeightCounting.CGTrueT hL _ G.wd))
    (hR : ∀ (D : D7) (X : RealSide D) (S : RatDat D.ntw) (YS : NExpRealS X.R X.cG S),
      ∃ hL : ∀ j, ℕ → PlE D.host → Module.End D.what₂.LL (S.WL j), (∀ j, 1 ≤ j → j ≤ D.R.m → HeckeStabR S j (hL j)) ∧
        (∀ j P, hL j 0 P = 1) ∧ GlobalTheory.ExportPin.Reads X.R X.cG S YS hL) :
    Nonempty (_root_.GlobalTheory.TwInputs.TwistNormChoice hL K B f T w Z Wt p0 t nch n xd c) := by
  obtain ⟨g, h1, h2, ⟨cg⟩⟩ := hG
  obtain ⟨k1, k2⟩ := _root_.GlobalTheory.TwInputs.JoinModel.embB_hk_commute_and_hEig_zero_of_built c.a.nt.toNBuilt
  obtain ⟨⟨u, hu⟩, hz⟩ := _root_.GlobalTheory.TwInputs.AtLayer.exists_frob_unit_and_hkF_zero_eq_of_built c.a.nt.toNBuilt (c.a.ratIn_hL ▸ c.a.ratIn.hL_zero)
  obtain ⟨f', s1, s2, s3⟩ := hR _ (realOf t hH hV hs) _ c.row.nexp
  obtain ⟨H, r1, r2⟩ := exists_hecke (realOf t hH hV hs) _ c.row.nexp e.ser.ex f' s1 s2 s3 u hu hz
  exact ⟨_root_.GlobalTheory.TwInputs.JoinModel.twistInputsOfBaseTuples (_root_.GlobalTheory.TwInputs.JoinModel.heckeSeriesOfRealHeight e H r1 r2 k1 k2) rfl HEq.rfl g h1 h2 hF cg fun hT v hv => base_of_untw _ hT v hv⟩
end GlobalTheory.TwInputs.AtLayer
