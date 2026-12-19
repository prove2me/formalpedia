-- Prove2me | solution 1 for GlobalTheory.Fc.S0.Open0ProofU.open_of_hypothesesUE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T09:39:20.342617+00:00
-- url     : https://prove2.me/submissions/f1127fbb-dbc1-4e0f-a49d-b07472167f7c

import Mathlib
import Definitions.hex_95.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_BhattScholzeCrystallineLattices
import Definitions.hex_a0.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_BoundAtTwoThreeFamily
import Definitions.hex_94.hex_44.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GeometricWeakTiesOfStrong
import Definitions.hex_25.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenUsedOfCenReal
import Definitions.hex_94.hex_18.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RhoMemOfMkEq
import Definitions.hex_49.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumRangeEqRoots
import Definitions.hex_b1.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MainTheoremPublishedInputsThirdStatement
import Definitions.hex_ae.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EntryPointGAtParametersStatement
import Definitions.hex_43.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeilUnitaryEntriesStatement
import Definitions.hex_b2.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_BkLawEntriesStatement
import Definitions.hex_fc.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LinkedBundlesGoodOfLocalLanglandsStatement
import Definitions.hex_b7.hex_14.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EntriesCombinedRealStatement
import Definitions.hex_f7.hex_21.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HarishChandraInputsCombinedStatement
import Definitions.hex_33.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_GoodFtEntriesStatement
import Definitions.hex_8a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RealGroupInputsCombinedStatement
import Definitions.hex_46.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EntryHPAAtParametersStatement
import Definitions.hex_7c.hex_34.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NonemptyExtensionEntriesStatement
import Definitions.hex_53.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeometricZeroConditionAllStatement
import Definitions.hex_aa.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HypothesisBundleConversions
import Definitions.hex_6a.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OpenFirstParametersOfPublishedUE
import Theorems.hex_fa.hex_9e.Thm_Formalism_G0_AllButLESmithP_down
import Theorems.hex_ab.hex_b3.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_Pieri_down
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_ad.hex_bf.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_down
import Theorems.hex_77.hex_13.Thm_Formalism_L2_Ker_Cd_IntegralLatticeDensity_SO_down
import Theorems.hex_93.hex_a5.Thm_Formalism_MainNotions_ColumnSystems_Pf_SegHyp_p0
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_9a.hex_c1.Thm_GlobalTheory_Fc_S0_ArithmeticGeometryHyps_geometricLemma
import Theorems.hex_8e.hex_71.Thm_GlobalTheory_Fc_S0_HypothesesUE_geometricLemma
import Theorems.hex_55.hex_6b.Thm_GlobalTheory_FlatDegreeCompare_ClaimOrd_down
import Theorems.hex_b7.hex_fe.Thm_GlobalTheory_FourthRootStd_down
import Theorems.hex_3a.hex_15.Thm_GlobalTheory_GreenBridge_green_of_regular
import Theorems.hex_a8.hex_82.Thm_GlobalTheory_Hk3_howeUnram_holds
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_2e.hex_9d.Thm_GlobalTheory_MatchTerm_Cl_down
import Theorems.hex_e2.hex_b8.Thm_GlobalTheory_Mem_LiteralAutomorphy_JoinOut_intro
import Theorems.hex_ce.hex_f1.Thm_GlobalTheory_RapidDecay_cuspRapidDecay
import Theorems.hex_a6.hex_5f.Thm_GlobalTheory_SeeSaw_TupModel_down
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_ee.hex_b2.Thm_GlobalTheory_SymLin_Rep_down
import Theorems.hex_3d.hex_7c.Thm_GlobalTheory_T_IwasawaDecomposition
import Theorems.hex_02.hex_d9.Thm_GlobalTheory_T_bk_law_entries
import Theorems.hex_a6.hex_5c.Thm_GlobalTheory_T_entries_combined_real
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_T_entry_hPA_at_parameters
import Theorems.hex_8a.hex_07.Thm_GlobalTheory_T_entry_point_g_at_parameters
import Theorems.hex_b6.hex_98.Thm_GlobalTheory_T_geometric_zero_condition_all
import Theorems.hex_c8.hex_dd.Thm_GlobalTheory_T_good_ft_entries
import Theorems.hex_4a.hex_1a.Thm_GlobalTheory_T_harish_chandra_inputs_combined
import Theorems.hex_5c.hex_3a.Thm_GlobalTheory_T_linked_bundles_good_of_local_langlands
import Theorems.hex_17.hex_04.Thm_GlobalTheory_T_main_theorem_published_inputs_third
import Theorems.hex_d1.hex_11.Thm_GlobalTheory_T_nonempty_extension_entries
import Theorems.hex_bd.hex_82.Thm_GlobalTheory_T_real_group_inputs_combined
import Theorems.hex_6e.hex_48.Thm_GlobalTheory_T_weil_unitary_entries
import Theorems.hex_1c.hex_b6.Thm_GlobalTheory_TateIsoFieldExt_down
import Theorems.hex_c2.hex_e2.Thm_GlobalTheory_TorsionGenerators_IsGenSystem_down


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Fc
open GlobalTheory GlobalTheory.Fc GlobalTheory.Fc.S0 GlobalTheory.Fc.S0.Open0ProofU
namespace GlobalTheory.Fc.S0.Open0ProofU
theorem _root_.solution : S0.HypothesesUE → ∀ (hL : GlobalTheory.Published.LocalLanglandsGL) (cDep : ℝ), S0.Open0 (prm1 hL cDep) := by
  intro P hL cDep
  have hNE : ∀ K B f T w Z Wt p0 t nch n xd c, GlobalTheory.HeightCounting.Up.NEl hL cDep K B f T w Z Wt p0 t nch n xd c →
      Nonempty (GlobalTheory.HeightCounting.Up.NEb hL K B f T w Z Wt p0 t nch n xd c) := fun _ _ _ _ _ _ _ _ _ _ _ _ _ x => ⟨x.1⟩
  have hB : ∀ (K : Ctx) (q : WPt (prm1 hL cDep).s K), GlobalTheory.Mem.R3.Rw.BkLaw (q.w.D q.Z) := fun _ q => q.x.nx.2.1.2.down
  have hPA := GlobalTheory.T.entry_hPA_at_parameters hL (GlobalTheory.HeightCounting.Up.NEl hL cDep) SExt.none (geoCl anyGeometry)
  have hDc := GlobalTheory.T.entry_point_g_at_parameters hL (GlobalTheory.HeightCounting.Up.NEl hL cDep) SExt.none (geoCl anyGeometry)
  have hTie := GlobalTheory.T.nonempty_extension_entries P.discreteSeriesCover P.harishChandraModules P.casselmanWallach P.weilRepresentationUnitaryPair
    P.discreteSeriesExists P.harishChandraFinite P.cuspRapidDecay hL _ SExt.none (geoCl anyGeometry) hNE
  have hJ := GlobalTheory.T.entries_combined_real P.weilRepresentationUnitaryPair P.discreteSeriesExists P.discreteSeriesCover P.harishChandraModules
    P.casselmanWallach P.harishChandraFinite P.cuspRapidDecay hL _ SExt.none (geoCl anyGeometry) hPA hDc hTie
  have hMi := GlobalTheory.T.main_theorem_published_inputs_third P.harishChandraFinite P.cuspRapidDecay P.discreteSeriesCover P.harishChandraModules P.casselmanWallach
    GlobalTheory.Hk3.howeUnram_holds P.weilRepresentationUnitaryPair P.weilSiegelFormulaUnitary P.siegelWeilUnitaryConvergent
    P.doublingMethod P.unramifiedDoublingGL P.discreteSeriesClassification P.strongApproxSU P.siegelWeilUnitaryConvergent2
    hL (GlobalTheory.HeightCounting.Up.NEl hL cDep) SExt.none (geoCl anyGeometry)
  have hDiv := GlobalTheory.T.bk_law_entries P.weilRepresentationUnitaryPair P.discreteSeriesExists P.harishChandraFinite P.cuspRapidDecay
    P.discreteSeriesCover P.harishChandraModules P.casselmanWallach hL _ SExt.none (geoCl anyGeometry) hB hMi.1
  have hLam := GlobalTheory.T.real_group_inputs_combined P.weilRepresentationUnitaryPair P.discreteSeriesExists P.harishChandraFinite P.cuspRapidDecay
    P.harishChandraAnalyticity P.discreteSeriesClassification P.cuspTraceClass P.dixmierMalliavinFactorisation
    P.flathFactorisation P.pseudoCoefficientUpq P.harishChandraCharacters P.langlandsClassification P.labesseWaldspurger
    P.zelevinskyPolynomialRing P.geometricLemma P.greenCuspidal hL (GlobalTheory.HeightCounting.Up.NEl hL cDep) SExt.none (geoCl anyGeometry)
  have hKap := GlobalTheory.T.harish_chandra_inputs_combined P.harishChandraFinite P.cuspRapidDecay P.discreteSeriesCover P.harishChandraModules
    P.casselmanWallach P.harishChandraAnalyticity P.discreteSeriesClassification P.cuspTraceClass
    P.dixmierMalliavinFactorisation P.flathFactorisation P.pseudoCoefficientUpq P.harishChandraCharacters
    P.langlandsClassification P.labesseWaldspurger P.zelevinskyPolynomialRing P.geometricLemma P.greenCuspidal
    hL _ SExt.none (geoCl anyGeometry) hLam
  have hGood := GlobalTheory.T.linked_bundles_good_of_local_langlands (GlobalTheory.GreenBridge.green_of_regular P.greenRegularCharacters) P.zelevinskyPolynomialRing
    P.depthZeroInertia hL (GlobalTheory.HeightCounting.Up.NEl hL cDep) SExt.none (geoCl anyGeometry) hNE
  have hLab := GlobalTheory.T.good_ft_entries (GlobalTheory.GreenBridge.green_of_regular P.greenRegularCharacters) P.zelevinskyPolynomialRing
    P.depthZeroInertia hL _ SExt.none (geoCl anyGeometry) hNE hGood.1
  have hGeo := GlobalTheory.T.geometric_zero_condition_all P.rayClassFieldSt hL (GlobalTheory.HeightCounting.Up.NEl hL cDep) SExt.none (geoCl anyGeometry) hNE hDiv hTie
  have hDf := GlobalTheory.T.weil_unitary_entries P.weilRepresentationUnitaryPair P.discreteSeriesExists P.harishChandraFinite P.cuspRapidDecay
    hL (GlobalTheory.HeightCounting.Up.NEl hL cDep) SExt.none (geoCl anyGeometry)
  exact ⟨hPA, hLam, hDiv, hDc, hJ, hTie, hLab, hGood.2, hGeo, hMi.2, hKap, hDf⟩
end GlobalTheory.Fc.S0.Open0ProofU
