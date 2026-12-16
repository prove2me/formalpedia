-- Prove2me | solution 1 for GlobalTheory.TripleDarboux.exists_ram_set
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:51:00.750388+00:00
-- url     : https://prove2.me/submissions/454ba0f0-246f-4eb6-9563-580158227d3a

import Mathlib
import Definitions.hex_a0.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGoodPlace
import Definitions.hex_a9.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsReading
import Definitions.hex_f2.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramHspOf
import Definitions.hex_09.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingInl
import Definitions.hex_42.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilDatumTransportAdelicSchwartzThetaTransStatement
import Definitions.hex_dc.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnitaryPartnerDiagStatement
import Definitions.hex_a9.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportedWeilDatumKeepsAdmissibleFormsStatement
import Definitions.hex_f2.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportedWeilDatumIsUnitaryAdelicSchwartzStatement
import Definitions.hex_d4.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousTransportedWeilDatumAdelicSchwartzStatement
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledSchroedingerModelSiegelRuleStatement
import Definitions.hex_be.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDoubledSchrodingerModelTransposedSiegelRulStatement
import Definitions.hex_83.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSelfDualLatticeSpaceFormHermitianNondeg
import Definitions.hex_d6.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianNegTraceZeroInvHermitianUnimodular
import Definitions.hex_fb.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinitePlaceVacuumAnyDarbouxCoordinatesStatement
import Definitions.hex_14.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateUnitaryAdelicIsoMapHaarAndFundamentalDo
import Definitions.hex_cb.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalDarbouxCoordinatesTensorHermitian
import Definitions.hex_8d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallySelfDualLatticeIndicatorIsVacuum
import Definitions.hex_e8.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasArchimedeanCharExponentsConjOfHasInfExp
import Definitions.hex_80.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictsToQuadraticSignPowOfRestrictsToQuadrati
import Definitions.hex_39.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjTauEOverRealPlace
import Definitions.hex_53.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAdmissibleCMBaseDataOfSquareTupleStanding
import Definitions.hex_44.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitCompletelyAuxiliaryPlaceOutsideFinset
import Definitions.hex_f8.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHermitianLatticeLocalBases
import Definitions.hex_c8.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNegConjMemberHermitianLatticeSpaceData
import Definitions.hex_98.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridSquareSkewSumSpaceIsSkewHermitianSelfDual
import Definitions.hex_0b.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FrameCoordsMemSelfDualLatticeCoordsIff
import Definitions.hex_68.hex_02.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LieAlgebrasAtPlaceActFockVectorsByFockOperators
import Definitions.hex_a1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharacterUnramifiedOffBad
import Definitions.hex_d8.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemClosedSubgroupOfLocalStabilizerPairs
import Definitions.hex_dc.hex_91.Def_Development_AbelianVarietyTheory_Statements_HaarFundamentalDomain_ExistsHaarFundDom
import Definitions.hex_e9.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeCharUnramifiedAtCofinitelyManyPlacesStatement
import Definitions.hex_1b.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeCharUnramifiedPlaceOfUnramifiedOnePrimeStatement
import Definitions.hex_1e.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyAlgHomCompletionOfSplitPlaceStatement
import Definitions.hex_05.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsWeilDatumCompGroupSwappingSymplecticEquivStatement
import Definitions.hex_79.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryEquivConjOfGramTransposeEqNegStatement
import Definitions.hex_d6.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryEquivInvTransposeOfGramInvStatement
import Definitions.hex_4b.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsTransposeGramCoordinateHomeomorphSymplectiStatement
import Definitions.hex_d3.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SymplecticHomTransposeGramDarbouxStatement
import Definitions.hex_7c.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TripleFrameBaseExists
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_c5.hex_de.Thm_Formalism_L2_Theta_resEta_inv
import Theorems.hex_1b.hex_1c.Thm_Formalism_L2_Theta_resEta_mul
import Theorems.hex_68.hex_09.Thm_Formalism_L2_Theta_resEta_parity
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_e2.hex_ed.Thm_Formalism_MainNotions_product_first_zeroth_parts_FreeT_key
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_4d.hex_72.Thm_Formalism_ResultantValuation_AdjugateJacobi_key
import Theorems.hex_55.hex_01.Thm_Formalism_landauIteratedDerivatives_key
import Theorems.hex_0c.hex_51.Thm_GlobalTheory_BasePairChar_unrAt_of_unramAt
import Theorems.hex_ce.hex_48.Thm_GlobalTheory_HeckeCharsOfSquare_resEta_inv
import Theorems.hex_07.hex_42.Thm_GlobalTheory_HeckeCharsOfSquare_resEta_mul
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_2e.hex_ad.Thm_GlobalTheory_IdemSupport_exists_placeIdem
import Theorems.hex_b0.hex_03.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CompletedLStripBounds_CompletedLBoundedInStrips_even
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_91.hex_f7.Thm_GlobalTheory_IsotropicVectorExistence_key
import Theorems.hex_b5.hex_38.Thm_GlobalTheory_KeyLemmaTwo_key
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_0a.hex_42.Thm_GlobalTheory_SplitCentral_hfin
import Theorems.hex_1c.hex_5a.Thm_GlobalTheory_StabDense_exists_placeIdem
import Theorems.hex_35.hex_dd.Thm_GlobalTheory_T_heckeChar_unramified_at_cofinitely_many_places
import Theorems.hex_c9.hex_7a.Thm_GlobalTheory_T_heckeChar_unramified_place_of_unramified_one_prime
import Theorems.hex_bd.hex_2b.Thm_GlobalTheory_T_nonempty_algHom_completion_of_split_place
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
import Theorems.hex_eb.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_key
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank
import Theorems.hex_75.hex_af.Thm_UpperTheory_MUQ_even
import Theorems.hex_28.hex_be.Thm_UpperTheory_MU_even


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.TripleDarboux
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model SplitsFully Chars HasExp)
namespace GlobalTheory.TripleDarboux
theorem _root_.solution {D : D7} {W W₁ X : HSp D} {α β : (AE D)ˣ →* Circle} (h : IsTriple W W₁ X α β) :
    ∃ T : Finset (HeightOneSpectrum (𝓞 D.host.F)),
      (∀ v ∈ T, Nonempty (D.host.E →ₐ[D.host.F] Fv D.host.F v) ∧ ¬ v.asIdeal ∣ differentIdeal ℤ (𝓞 D.host.F)) ∧
      (∀ w : HeightOneSpectrum (𝓞 D.host.E), w.under (𝓞 D.host.F) ∈ T → ¬ GlobalTheory.LFun.UnrAt (α / β) w) ∧
      ∀ w : HeightOneSpectrum (𝓞 D.host.E), w.under (𝓞 D.host.F) ∉ T → GlobalTheory.LFun.UnrAt α w ∧ GlobalTheory.LFun.UnrAt β w := by
  classical
  have hfin := (GlobalTheory.T.heckeChar_unramified_at_cofinitely_many_places D α h.hecA).union (GlobalTheory.T.heckeChar_unramified_at_cofinitely_many_places D β h.hecB)
  have hν : IsHeckeChar D (α / β) :=
    ⟨h.hecA.1.div' h.hecB.1, fun x => by rw [MonoidHom.div_apply, h.hecA.2, h.hecB.2, div_one]⟩
  have hr : ResEta D (α / β) 0 := by
    have := resEta_mul h.resA (resEta_inv h.resB)
    rw [← div_eq_mul_inv] at this
    have h1 := h.rank
    obtain ⟨m, hm⟩ := h.even
    exact resEta_parity this (by omega)
  have key : ∀ v ∈ hfin.toFinset.image (fun w => w.under (𝓞 D.host.F)), ∃ ε, IsPlaceIdem D v ε ∧
      ¬ GlobalTheory.WeilParts.NonSplitAt D v ε ∧ ¬ GlobalTheory.WeilParts.UnramAt ε (α / β) ∧
        ¬ v.asIdeal ∣ differentIdeal ℤ (𝓞 D.host.F) := by
    intro v hv
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨ε, hε⟩ := GlobalTheory.StabDense.exists_placeIdem (D := D) (w.under (𝓞 D.host.F))
    refine ⟨ε, hε, (h.ram _ ε hε).resolve_left fun hu => ?_⟩
    rcases hfin.mem_toFinset.1 hw with hw | hw
    · exact hw (GlobalTheory.BasePairChar.unrAt_of_unramAt hε hu.1 rfl)
    · exact hw (GlobalTheory.BasePairChar.unrAt_of_unramAt hε hu.2 rfl)
  refine ⟨hfin.toFinset.image (fun w => w.under (𝓞 D.host.F)), fun v hv => ?_, fun w hw hu => ?_, fun w hw => ?_⟩
  · obtain ⟨ε, h1, h2, -, h4⟩ := key v hv
    exact ⟨GlobalTheory.T.nonempty_algHom_completion_of_split_place D v ε h1 h2, h4⟩
  · obtain ⟨ε, h1, -, h3, -⟩ := key _ hw
    exact h3 (GlobalTheory.T.heckeChar_unramified_place_of_unramified_one_prime D _ hν hr _ ε h1 w rfl hu)
  · by_contra hn
    refine hw (Finset.mem_image_of_mem _ (hfin.mem_toFinset.2 ?_))
    by_cases ha : GlobalTheory.LFun.UnrAt α w
    · exact Or.inr fun hb => hn ⟨ha, hb⟩
    · exact Or.inl ha
end GlobalTheory.TripleDarboux
