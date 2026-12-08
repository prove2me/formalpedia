-- Prove2me | solution 1 for GlobalTheory.SeeConjRead.read_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T05:40:18.146976+00:00
-- url     : https://prove2.me/submissions/4113eae2-ba81-47b2-a66d-4f68e73db0c1

import Mathlib
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_68.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatSelfDualOfUnimod
import Definitions.hex_2d.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsTransportAdelicCorrection
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_7b.hex_11.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EvalTIota
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_8e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GenusTypePlaceSetNotConjugatePlacesStatement
import Definitions.hex_66.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagVecMemAndSpanStatement
import Definitions.hex_1b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsLatticeFrameLiftingSpanningVectorsModStatement
import Definitions.hex_da.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagBasisLiftGramSignedPermutationStatement
import Definitions.hex_c0.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelCongruenceIffFlagConditionsStatement
import Definitions.hex_c2.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CharacterArgumentCongrRootEntrySumModStatement
import Definitions.hex_fc.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryLiftedFlagBasisReduceModLevelStatement
import Definitions.hex_e7.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricUnipotentMemOfFlagBasisDualStatement
import Definitions.hex_4e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymmetricUnipotentMemOfFlagCongruenceDualStatement
import Definitions.hex_76.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagRootSumDualEqSymmetricEdgeSumStatement
import Definitions.hex_e3.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralAdeleCongrZeroOfResiduesSquarefreeStatement
import Definitions.hex_4b.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TypePrimesProductNotMemSqPlaceStatement
import Definitions.hex_fc.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TypePrimePlaceMemOrConjGenusTypePlaceSetStatement
import Definitions.hex_3c.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIntegralAdelePrescribedResiduesAndConjStatement
import Definitions.hex_19.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFiniteAdditiveCharNeOneAtEachPrimeStatement
import Definitions.hex_80.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ResidueSupportSinglePlaceToConjugatePairSlotStatement
import Definitions.hex_30.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CharacterResidueFieldsEqProdGenericShiftStatement
import Definitions.hex_b7.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsDiagonalFrameChangeUnweightingSymEdgesStatement
import Definitions.hex_ac.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RestrictedBlockUnipotentSymmetric
import Theorems.hex_06.hex_39.Thm_GlobalTheory_FlagBasis_read_inst
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_be.hex_f8.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_star
import Theorems.hex_5b.hex_88.Thm_Formalism_FourierDecayAlt_P_DeterminantVectorSums_star
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_47.hex_13.Thm_Formalism_L2_SG_EvalTIota_finE_brg_i
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_c6.hex_89.Thm_GlobalTheory_FlagBasis_isRefFrame_setting
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_47.hex_a2.Thm_GlobalTheory_GalTheta_IsTr_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.Core.Rk GlobalTheory.Core.Mi
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.SeeConjRead
theorem _root_.solution {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) (h : X.B.I = Formalism.L2.SG.InstExistsPf.instOf D)
    (Pg : Finset (Pl D.host.E)) (hPg : GlobalTheory.Core.Mi.IsTypePlaces Pg)
    (hnc : ∀ PP ∈ Pg, ∀ PP' ∈ Pg, ¬ Formalism.IndefR.Lev.IsConjPl (D := D) PP PP')
    (ψ0 : ∀ PP : Pl D.host.E, AddChar (kP PP) ℂ) (hψ : IsGenericPsi Pg ψ0) :
    ∃ β : GL (Fin (D.sp.Y 0).rank) (Lev.EAf D),
      Formalism.L2.DIV.IsFrame β (Formalism.L2.Herm.crdLat (D.sp.Y 0) (D.sp.Y 0).L0) ∧
      ∀ κ : GA D (D.sp.Y 0), ((iotaX X h κ).2 ∈ X.K2 ↔ Lev.finE (D.sp.Y 0) κ ∈ Formalism.L2.DIV.St β ∧
          ∀ PP ∈ Pg, redFn β PP (Lev.finE (D.sp.Y 0) κ) ∈ unipSym (kP PP) (D.sp.Y 0).rank D.R.rS D.R.k) ∧
        ((iotaX X h κ).2 ∈ X.K2 → star (X.chi2 (iotaX X h κ).2) =
          ∏ PP ∈ Pg, ψ0 PP (edgeSum (symEdge D.R.rS D.R.k) (redFn β PP (Lev.finE (D.sp.Y 0) κ)))) := by
  have key : ∀ (I : AutInst) (hI : I = Formalism.L2.SG.InstExistsPf.instOf D) (g : ℕ) (_ : g = D.host.g 0 * D.host.g 1)
      (e0 f0 : Fin D.R.rS → VA I) (z0 : VA I) (bw bwd : Fin D.R.k → VA I) (ew : I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F)
      (_ : GlobalTheory.FlagBasis.IsRefFrame I g e0 f0 z0 bw bwd ew) (_ : I.n = D.R.r) (psiEf : I.E ⊗[I.F] Formalism.MainNotions.S.Af I.F → ℂ)
      (_ : ∀ x y, psiEf (x + y) = psiEf x * psiEf y) (_ : ∀ x ∈ IntAf I.F I.E, psiEf x = 1)
      (_ : ∀ x : I.E, psiEf (Formalism.UG.inclE (F := I.F) (Formalism.MainNotions.S.Af I.F) x) * psiEinf I x = 1),
      ∃ β : GL (Fin (D.sp.Y 0).rank) (Lev.EAf D),
      Formalism.L2.DIV.IsFrame β (Formalism.L2.Herm.crdLat (D.sp.Y 0) (D.sp.Y 0).L0) ∧
      ∀ κ : GA D (D.sp.Y 0), ((castGA hI.symm (Formalism.IndefR.RationalEmbedding.iota D κ)).2 ∈ K2set I g e0 z0 bw ↔
          Lev.finE (D.sp.Y 0) κ ∈ Formalism.L2.DIV.St β ∧
          ∀ PP ∈ Pg, redFn β PP (Lev.finE (D.sp.Y 0) κ) ∈ unipSym (kP PP) (D.sp.Y 0).rank D.R.rS D.R.k) ∧
        ((castGA hI.symm (Formalism.IndefR.RationalEmbedding.iota D κ)).2 ∈ K2set I g e0 z0 bw →
          star (chi2f I psiEf g e0 f0 z0 bw bwd (castGA hI.symm (Formalism.IndefR.RationalEmbedding.iota D κ)).2) =
          ∏ PP ∈ Pg, ψ0 PP (edgeSum (symEdge D.R.rS D.R.k) (redFn β PP (Lev.finE (D.sp.Y 0) κ)))) := by
    intro I hI g hg e0 f0 z0 bw bwd ew hF hn psiEf hadd hint hrat
    subst hI hg
    obtain ⟨β, hβ, hK⟩ := GlobalTheory.FlagBasis.read_inst D e0 f0 z0 bw bwd ew hF hn psiEf hadd hint hrat Pg hPg hnc ψ0 hψ
    refine ⟨β, hβ, fun κ => ?_⟩
    have e := Formalism.L2.SG.EvalTIota.finE_brg_i (Formalism.IndefR.RationalEmbedding.iota D κ)
    have e2 : Lev.finE (D.sp.Y 0) κ = ((Formalism.IndefR.RationalEmbedding.iota D κ).2.1 : GL (Fin (D.sp.Y 0).rank) (Lev.EAf D)) :=
      (congrArg (Lev.finE (D.sp.Y 0)) ((Formalism.IndefR.RationalEmbedding.iota D).symm_apply_apply κ)).symm.trans e
    have hx := hK (Formalism.IndefR.RationalEmbedding.iota D κ).2
    generalize Lev.finE (D.sp.Y 0) κ = y at e2 ⊢
    subst e2
    exact hx
  exact key X.B.I h X.B.g X.g_eq X.e0 X.f0 X.z0 X.bw X.bwd X.ew (GlobalTheory.FlagBasis.isRefFrame_setting X) X.n_eq X.psiEf
    X.psiEf_add X.psiEf_int X.psiEf_rat
end GlobalTheory.SeeConjRead
