-- Prove2me | solution 1 for Formalism.L2.SG.Pf.CarrierXAll.carrierDataBuilt_of_hyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T10:18:50.802297+00:00
-- url     : https://prove2.me/submissions/fb94038e-c5ec-4b0b-b928-34985dbd9dda

import Mathlib
import Definitions.hex_1c.hex_96.Def_Formalism_HermitianCurvature_StatementSz
import Definitions.hex_b4.hex_bd.Def_Formalism_HermitianCurvature_StatementTop
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_92.hex_b3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierDataBuiltOfCompactTest
import Definitions.hex_1a.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierTParNums
import Definitions.hex_dd.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierTTypes
import Definitions.hex_c7.hex_06.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_GridsRichITc
import Definitions.hex_82.hex_48.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_PolynomialLeDecayThreshold
import Definitions.hex_ed.hex_ff.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CoefCCT
import Definitions.hex_9b.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarPinVt
import Definitions.hex_73.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierPropGram
import Definitions.hex_27.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_AmpTensorDSdNonemptyOfSubsingleton
import Definitions.hex_22.hex_78.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_SzHypOf
import Definitions.hex_f5.hex_5b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyCriticalLevelLowerBound
import Definitions.hex_2a.hex_53.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyFormalDegreeLowerBound
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
import Definitions.hex_ab.hex_1d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierTTypesClosed
import Definitions.hex_71.hex_25.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_LocUniqGen
import Definitions.hex_d4.hex_e4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarPinVtPtSome
import Definitions.hex_9b.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarPinVtRZero
import Definitions.hex_6c.hex_f3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarPinVtLZero
import Definitions.hex_ea.hex_00.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_WeightDeterminantBlockEq
import Definitions.hex_05.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierXJoint
import Definitions.hex_77.hex_ae.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierXJointAt
import Definitions.hex_92.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierXCap
import Definitions.hex_e0.hex_7a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_EnergyCompactTestBound
import Definitions.hex_76.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CoefDecay
import Definitions.hex_86.hex_1e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_Admissible
import Definitions.hex_55.hex_6f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierInputExistsCompact
import Definitions.hex_49.hex_56.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierPOfRepairedModel
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Definitions.hex_d9.hex_d5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TLFinal
import Definitions.hex_6a.hex_91.Def_Formalism_HermitianCurvature_HeisenbergConjugationMeasurePreserving
import Definitions.hex_d0.hex_31.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BetaCutoffLimit
import Definitions.hex_28.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RealInputsBuiltClosedForm
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_21.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierXAll
import Theorems.hex_1d.hex_ae.Thm_Formalism_L2_SG_Pf_CarrierXAll_parNumsE_of
import Theorems.hex_1c.hex_7d.Thm_Formalism_L2_SG_Pf_CarrierXAll_typesE_of
import Theorems.hex_3b.hex_31.Thm_Formalism_L2_SG_Pf_CarrierXAll_cut_len
import Theorems.hex_79.hex_59.Thm_Formalism_L2_SG_Pf_CarrierXAll_carrierDataBuilt_of_towers
import Theorems.hex_71.hex_02.Thm_Formalism_L2_SG_Pf_CarrierXAll_fcT_smooth
import Theorems.hex_5e.hex_c1.Thm_Formalism_L2_SG_Pf_CarrierXAll_lift_compact_test_towers
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_82.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx4_top
import Theorems.hex_8a.hex_9f.Thm_Formalism_FourierDecayAlt_P_RuleGD_fc
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_45.hex_34.Thm_Formalism_FourierDecayAlt_P_type_projectors_exist
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_3b.hex_8b.Thm_Formalism_L2_SG_Pf_CarrierSz_cut_len
import Theorems.hex_2e.hex_84.Thm_Formalism_L2_SG_Pf_CarrierT_exists_Cc_data
import Theorems.hex_85.hex_02.Thm_Formalism_L2_SG_Pf_CarrierT_frames_carrierInT
import Theorems.hex_a4.hex_76.Thm_Formalism_L2_SG_Pf_CarrierT_gridsOK_ITc
import Theorems.hex_30.hex_2b.Thm_Formalism_L2_SG_Pf_CarrierT_isBuiltPlace_carrierInT
import Theorems.hex_2f.hex_0c.Thm_Formalism_L2_SG_Pf_CarrierT_poly_le_decayThreshold
import Theorems.hex_6d.hex_2f.Thm_Formalism_L2_SG_Pf_CarrierT_sliceBudget_decayThreshold
import Theorems.hex_ad.hex_9c.Thm_Formalism_L2_SG_Pf_CarrierXAll_coefCap_ITc
import Theorems.hex_b1.hex_2c.Thm_Formalism_L2_SG_Pf_CarrierXAll_jointTensor_compact_test
import Theorems.hex_83.hex_4d.Thm_Formalism_L2_SG_Pf_Carrier_CarPinVt_lZero_of_choice
import Theorems.hex_8d.hex_53.Thm_Formalism_L2_SG_Pf_Carrier_CarPinVt_ptSome_of
import Theorems.hex_0e.hex_22.Thm_Formalism_L2_SG_Pf_Carrier_CarPinVt_rZero_carrierInT
import Theorems.hex_2a.hex_41.Thm_Formalism_L2_SG_Pf_Carrier_CarPinVt_wtTie_carrierInT
import Theorems.hex_bf.hex_49.Thm_Formalism_L2_SG_Pf_CoefCCT_coefCC_carrierInTc
import Theorems.hex_7a.hex_0d.Thm_Formalism_L2_SG_Pf_FinLeviPf_SA_symm
import Theorems.hex_20.hex_00.Thm_Formalism_L2_SG_RootPatterns_place
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_52.hex_44.Thm_Formalism_MainNotions_S_Inh_amp_isHCParam_lamD
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_26.hex_53.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_symm_8d5f0ee26747
import Theorems.hex_39.hex_c4.Thm_P2M_Formalism_MainNotions_BridgeLemma__c3eqv_Carry_trans_9a77edd08c59


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped Matrix
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped Matrix
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped Matrix
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.CarrierXAll
open Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.BaseOf Formalism.L2.SG.Pf.Built Formalism.L2.SG.LocWSOf Formalism.L2.SG.Pf.CarrierT Formalism.L2.SG.RealObj
open Formalism.L2.SG.Pf.Carrier.CarPinVt
attribute [local instance] Formalism.BasicNotions.Host.cmStar instCM
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D) {θ : ℝ} (C : Choice X θ)
variable [Fact Formalism.L2.SG.Pf.CarrierT.CoefCapAll]
namespace Formalism.L2.SG.Pf.CarrierXAll
theorem _root_.solution (Cb : ℝ) (hLift : LiftAt3 Cb) (hCap : CapFromHC) {large₂ : SizeData₂ D} {C' Cl Cg cb Cu cT CT : ℝ}
    (hS0 : StandingHypotheses D large₂ C' Cl Cg cb Cu cT CT) (hCl1000 : 1000 ≤ Cl) (hk18 : 1801 ≤ D.R.k) (Cc C₆ : ℝ) (u u' : D.what₂.Word)
    (e : InfinitePlace D.host.E ≃ D.what₂.Tau) (he : PlaceTie X e) (CA : ℝ) (de de' : ℕ → ℝ) (l : ℕ)
    (i0 i0' : ∀ _ : InfinitePlace X.B.I.F, Fin D.R.k) (sc : ℝ) (FdN FdN' : Set X.B.I.Ginf)
    (νq : X.B.I.Ginf → Measure X.B.I.Ginf) (jn : ℝ)
    (a b : ∀ j : Fin (nfE D), X.B.H (tauE X e j)) (ξ : ∀ j : Fin (nfE D), X.Vloc u (tauE X e j))
    (ξ' : ∀ j : Fin (nfE D), X.Vloc u' (tauE X e j)) (cc : Fin (nfE D) → ℂ)
    (hleaf : XLeafAt X C u u' e he (host_v D) CA de de' l i0 i0' sc FdN FdN' νq jn a b ξ ξ' cc)
    (h5 : ∀ (w : D.what₂.Word) τ, ¬ IsTop D τ → uOne D w τ D.R.k = vOne D τ (D.R.k - 1) - 1 / 2)
    (hde : de = Formalism.MainNotions.BridgeLemma.deOf D u) (hde' : de' = Formalism.MainNotions.BridgeLemma.deOf D u')
    (hOk : ∀ w, ((Formalism.L2.SG.SpectralTiesReal.gOf D e).place w).Ok)
    (hw : Formalism.FourierDecayAlt.Sz.IsWord D.R.k de) (hw' : Formalism.FourierDecayAlt.Sz.IsWord D.R.k de') (hl1 : 1 ≤ l) (hl2 : l + 2 ≤ D.R.k)
    (hne : de l ≠ de' l)
    (hlen : 6 * ((4 * Formalism.FourierDecayAlt.C.Kst * (D.R.rS + 1) : ℕ) : ℝ) ^ 3 + 6 * ((4 * Formalism.FourierDecayAlt.C.Kst * (D.R.rS + 1) : ℕ) : ℝ) ≤ (D.s.Del : ℝ) / 2 - 5 / 2)
    (hLc : Cc * ((D.R.k : ℝ) * ((4 * Formalism.FourierDecayAlt.C.Kst * (D.R.rS + 1) : ℕ) : ℝ) * ((D.R.rS : ℝ) + 1) ^ 2 + ((4 * Formalism.FourierDecayAlt.C.Kst * (D.R.rS + 1) : ℕ) : ℝ) ^ 2 * ((D.R.rS : ℝ) + 1) ^ 2 + ((4 * Formalism.FourierDecayAlt.C.Kst * (D.R.rS + 1) : ℕ) : ℝ) ^ 3) ≤
      (D.s.Del : ℝ) / 2 - 5 / 2)
    (hLd : Cd * ((D.R.k : ℝ) * ((4 * Formalism.FourierDecayAlt.C.Kst * (D.R.rS + 1) : ℕ) : ℝ) * ((D.R.rS : ℝ) + 1) ^ 2 + ((4 * Formalism.FourierDecayAlt.C.Kst * (D.R.rS + 1) : ℕ) : ℝ) ^ 2 * ((D.R.rS : ℝ) + 1) ^ 2 + ((4 * Formalism.FourierDecayAlt.C.Kst * (D.R.rS + 1) : ℕ) : ℝ) ^ 3) ≤
      (D.s.Del : ℝ) / 2 - 5 / 2)
    (hC6 : C₆ * ((D.R.k : ℝ) * ((4 * Formalism.FourierDecayAlt.C.Kst * (D.R.rS + 1) : ℕ) : ℝ) * ((D.R.rS : ℝ) + 1) ^ 2 + ((4 * Formalism.FourierDecayAlt.C.Kst * (D.R.rS + 1) : ℕ) : ℝ) ^ 2 * ((D.R.rS : ℝ) + 1) ^ 2) ≤ (D.s.Del : ℝ) / 2 - 5 / 2)
    (hCA : Cc ≤ CA) (hCAd : Cd ≤ CA)
    (hLe : Ce * ((D.R.k : ℝ) * ((4 * Formalism.FourierDecayAlt.C.Kst * (D.R.rS + 1) : ℕ) : ℝ) * ((D.R.rS : ℝ) + 1) ^ 2 + ((4 * Formalism.FourierDecayAlt.C.Kst * (D.R.rS + 1) : ℕ) : ℝ) ^ 2 * ((D.R.rS : ℝ) + 1) ^ 2 + ((4 * Formalism.FourierDecayAlt.C.Kst * (D.R.rS + 1) : ℕ) : ℝ) ^ 3) ≤
      (D.s.Del : ℝ) / 2 - 5 / 2)
    (hC6e : fourierDecayLevelZeroConst * ((D.R.k : ℝ) * ((4 * Formalism.FourierDecayAlt.C.Kst * (D.R.rS + 1) : ℕ) : ℝ) * ((D.R.rS : ℝ) + 1) ^ 2 + ((4 * Formalism.FourierDecayAlt.C.Kst * (D.R.rS + 1) : ℕ) : ℝ) ^ 2 * ((D.R.rS : ℝ) + 1) ^ 2) ≤ (D.s.Del : ℝ) / 2 - 5 / 2)
    (hCAe : Ce ≤ CA)
    (h : ℝ) (hgap : ∀ j, Formalism.QuantumDeterminants.GapAtLeast (epsSH D.R) (lamD D (e (plE D j))) h)
    (hok : Formalism.FourierDecayAlt.ThreeDimData.GapOK D.R.k D.R.rS h) (hAh : decayThreshold (|Cc| + |Cd| + |Ce|) D.R.k D.R.rS ≤ h / 2)
    (hi : ∀ v, i0 v = i0' v) (hPRE : PtRepExists X u u' sc i0 i0') (hsc : 0 < sc) (hNu : NuQPin X u u' νq)
    (hE2 : ∀ (Θ : ∀ j : Fin (nfE D), Formalism.FourierDecayAlt.Top.TopLift D.R.k D.R.rS (X.Vloc u (tauE X e j)) (X.Vloc u' (tauE X e j)))
      (TP : ∀ j : Fin (nfE D), Formalism.FourierDecayAlt.Top.TypeProj (parE e u u' de de' j) (towersOf X C u u' e j).base.π
        (towersOf X C u u' e j).base.z (m0E X C u u' e j *ᵥ nuE X C u' e i0' j)) (A₀ : ℝ),
      Formalism.FourierDecayAlt.D.IsBuilt (sOf (ITc X C u u' e he (host_v D) CA de de' l (gridT e l) (grid1T e l) (fcT X C e u u' a b ξ ξ' cc) cutStd i0' Θ TP A₀)) (ITc X C u u' e he (host_v D) CA de de' l (gridT e l) (grid1T e l) (fcT X C e u u' a b ξ ξ' cc) cutStd i0' Θ TP A₀).T (ITc X C u u' e he (host_v D) CA de de' l (gridT e l) (grid1T e l) (fcT X C e u u' a b ξ ξ' cc) cutStd i0' Θ TP A₀).fc (ITc X C u u' e he (host_v D) CA de de' l (gridT e l) (grid1T e l) (fcT X C e u u' a b ξ ξ' cc) cutStd i0' Θ TP A₀).χ (nuE X C u' e i0') (m0E X C u u' e) (ITc X C u u' e he (host_v D) CA de de' l (gridT e l) (grid1T e l) (fcT X C e u u' a b ξ ξ' cc) cutStd i0' Θ TP A₀).top A₀ →
      (∏ v, (Formalism.FourierDecayAlt.B.normSq ((ITc X C u u' e he (host_v D) CA de de' l (gridT e l) (grid1T e l) (fcT X C e u u' a b ξ ξ' cc) cutStd i0' Θ TP A₀).T v).base ((ITc X C u u' e he (host_v D) CA de de' l (gridT e l) (grid1T e l) (fcT X C e u u' a b ξ ξ' cc) cutStd i0' Θ TP A₀).fc v)).toReal /
        Formalism.FourierDecayAlt.D.GamLev (sOf (ITc X C u u' e he (host_v D) CA de de' l (gridT e l) (grid1T e l) (fcT X C e u u' a b ξ ξ' cc) cutStd i0' Θ TP A₀)).G.k (sOf (ITc X C u u' e he (host_v D) CA de de' l (gridT e l) (grid1T e l) (fcT X C e u u' a b ξ ξ' cc) cutStd i0' Θ TP A₀)).G.r (Formalism.FourierDecayAlt.D.kapG (sOf (ITc X C u u' e he (host_v D) CA de de' l (gridT e l) (grid1T e l) (fcT X C e u u' a b ξ ξ' cc) cutStd i0' Θ TP A₀)).g (Formalism.FourierDecayAlt.S6.rd D.host.E))
          (Formalism.FourierDecayAlt.D.deG (sOf (ITc X C u u' e he (host_v D) CA de de' l (gridT e l) (grid1T e l) (fcT X C e u u' a b ξ ξ' cc) cutStd i0' Θ TP A₀)).g (Formalism.FourierDecayAlt.S6.rd D.host.E)) 0) = jn) :
    CarrierDataBound X u u' sc i0 i0' FdN FdN' νq jn CA (Formalism.L2.SG.SpectralTiesReal.gOf D e) de de' l C₆ Cc Cb := by
  obtain ⟨hka, hkb, hrest⟩ := hleaf
  have hsm := fun j => fcT_smooth X C e u u' a b ξ ξ' cc j (hkb j)
  have hN := parNumsE_of (D := D) u u' e de de' h5 hde hde'
  have hty := typesE_of X C hCap u u' e de de' h5 hde hde'
  set TP := tpOf X C Formalism.FourierDecayAlt.P.type_projectors_exist u u' e de de' i0' hN hty with hTPdef
  set Θ0 : ∀ j : Fin (nfE D), Formalism.FourierDecayAlt.Top.TopLift D.R.k D.R.rS (X.Vloc u (tauE X e j)) (X.Vloc u' (tauE X e j)) :=
    fun _ => liftId with hΘ0
  set A₀ := decayThreshold (|Cc| + |Cd| + |Ce|) D.R.k D.R.rS with hA₀
  have hA0 : 0 ≤ A₀ := by
    rw [hA₀]; unfold decayThreshold; positivity
  have hCC : |Cc| ≤ |Cc| + |Cd| + |Ce| := by have := abs_nonneg Cd; have := abs_nonneg Ce; linarith
  have hCD : |Cd| ≤ |Cc| + |Cd| + |Ce| := by have := abs_nonneg Cc; have := abs_nonneg Ce; linarith
  have hCE : |Ce| ≤ |Cc| + |Cd| + |Ce| := by have := abs_nonneg Cc; have := abs_nonneg Cd; linarith
  have thr : ∀ c : ℝ, |c| ≤ |Cc| + |Cd| + |Ce| →
      c * ((D.R.rS : ℝ) + 1) ^ 4 * (((4 * Formalism.FourierDecayAlt.C.Kst * (D.R.rS + 1) : ℕ) : ℝ) * (2 * (D.R.rS : ℝ) + D.R.k + 1) ^ 2 + (2 * (D.R.rS : ℝ) + D.R.k + 1) ^ 3) ≤ A₀ := by
    intro c hc
    have h1 := poly_le_decayThreshold (sOf (ITc X C u u' e he (host_v D) CA de de' l (gridT e l) (grid1T e l) (fcT X C e u u' a b ξ ξ' cc) cutStd i0' Θ0 TP (decayThreshold (|Cc| + |Cd| + |Ce|) D.R.k D.R.rS))) (|Cc| + |Cd| + |Ce|)
    have hP : 0 ≤ ((D.R.rS : ℝ) + 1) ^ 4 * (((4 * Formalism.FourierDecayAlt.C.Kst * (D.R.rS + 1) : ℕ) : ℝ) * (2 * (D.R.rS : ℝ) + D.R.k + 1) ^ 2 + (2 * (D.R.rS : ℝ) + D.R.k + 1) ^ 3) := by
      positivity
    have h2 : c * ((D.R.rS : ℝ) + 1) ^ 4 * (((4 * Formalism.FourierDecayAlt.C.Kst * (D.R.rS + 1) : ℕ) : ℝ) * (2 * (D.R.rS : ℝ) + D.R.k + 1) ^ 2 + (2 * (D.R.rS : ℝ) + D.R.k + 1) ^ 3) ≤
        (|Cc| + |Cd| + |Ce|) * ((D.R.rS : ℝ) + 1) ^ 4 * (((4 * Formalism.FourierDecayAlt.C.Kst * (D.R.rS + 1) : ℕ) : ℝ) * (2 * (D.R.rS : ℝ) + D.R.k + 1) ^ 2 + (2 * (D.R.rS : ℝ) + D.R.k + 1) ^ 3) := by
      calc c * ((D.R.rS : ℝ) + 1) ^ 4 * (((4 * Formalism.FourierDecayAlt.C.Kst * (D.R.rS + 1) : ℕ) : ℝ) * (2 * (D.R.rS : ℝ) + D.R.k + 1) ^ 2 + (2 * (D.R.rS : ℝ) + D.R.k + 1) ^ 3)
          = c * (((D.R.rS : ℝ) + 1) ^ 4 * (((4 * Formalism.FourierDecayAlt.C.Kst * (D.R.rS + 1) : ℕ) : ℝ) * (2 * (D.R.rS : ℝ) + D.R.k + 1) ^ 2 + (2 * (D.R.rS : ℝ) + D.R.k + 1) ^ 3)) := by ring
        _ ≤ (|Cc| + |Cd| + |Ce|) * (((D.R.rS : ℝ) + 1) ^ 4 * (((4 * Formalism.FourierDecayAlt.C.Kst * (D.R.rS + 1) : ℕ) : ℝ) * (2 * (D.R.rS : ℝ) + D.R.k + 1) ^ 2 + (2 * (D.R.rS : ℝ) + D.R.k + 1) ^ 3)) := mul_le_mul_of_nonneg_right ((le_abs_self c).trans hc) hP
        _ = _ := by ring
    exact h2.trans h1
  have hcc0 : CoefCC (ITc X C u u' e he (host_v D) CA de de' l (gridT e l) (grid1T e l) (fcT X C e u u' a b ξ ξ' cc) cutStd i0' Θ0 TP (decayThreshold (|Cc| + |Cd| + |Ce|) D.R.k D.R.rS)) :=
    Formalism.L2.SG.Pf.CoefCCT.coefCC_carrierInTc C u u' e he (host_v D) CA de de' l (gridT e l) (grid1T e l) a b ξ ξ' cc cutStd
      (nuE X C u' e i0') (m0E X C u u' e) Θ0 TP A₀ (fun _ => h) (fun _ => Formalism.MainNotions.S.Inh.amp_isHCParam_lamD D _) hgap
      (fun _ => hok) hA0 (fun _ => hAh) hka hkb
  have hLd' : Formalism.FourierDecayAlt.JCT.LongCut Cd (sOf (ITc X C u u' e he (host_v D) CA de de' l (gridT e l) (grid1T e l) (fcT X C e u u' a b ξ ξ' cc) cutStd i0' Θ0 TP (decayThreshold (|Cc| + |Cd| + |Ce|) D.R.k D.R.rS))) :=
    fun v => le_of_le_of_eq hLd (cut_len (ITc X C u u' e he (host_v D) CA de de' l (gridT e l) (grid1T e l) (fcT X C e u u' a b ξ ξ' cc) cutStd i0' Θ0 TP (decayThreshold (|Cc| + |Cd| + |Ce|) D.R.k D.R.rS)) v).symm
  have hBold := isBuiltPlace_carrierInT X C Cd u u' e he (host_v D) CA de de' l (gridT e l) (grid1T e l)
    (fcT X C e u u' a b ξ ξ' cc) cutStd (nuE X C u' e i0') (m0E X C u u' e) Θ0 TP A₀ hN hty
    (frames_carrierInT X C u u' e he (host_v D) CA de de' l (gridT e l) (grid1T e l) (fcT X C e u u' a b ξ ξ' cc) cutStd i0'
      Θ0 TP A₀) hcc0 (coefCap_ITc X C hS0 hCl1000 hk18 u u' e he (host_v D) CA de de' l (gridT e l) (grid1T e l) a b ξ ξ' cc cutStd
      i0' Θ0 TP A₀ hkb) hw hw' hl1 hl2 hne
    (gridsOK_ITc X C u u' e he (host_v D) CA de de' l (fcT X C e u u' a b ξ ξ' cc) cutStd i0' Θ0 TP A₀ hlen hOk hl2)
    hLd' hCAd hsm (thr Cd hCD)
  have hdata := exists_Cc_data.choose_spec X C u u' e he (host_v D) CA de de' l (gridT e l) (grid1T e l)
    (fcT X C e u u' a b ξ ξ' cc) cutStd (nuE X C u' e i0') (m0E X C u u' e) Θ0 TP A₀ hBold
  obtain ⟨Θ, hΘ, hDD⟩ := lift_compact_test_towers Cb hLift X C u u' e de de' l hl2 hdata
  have hpin := hrest Θ TP A₀
  have hcap := coefCap_ITc X C hS0 hCl1000 hk18 u u' e he (host_v D) CA de de' l (gridT e l) (grid1T e l) a b ξ ξ' cc cutStd
    i0' Θ TP A₀ hkb
  have hW := wtTie_carrierInT X C u u' e he (host_v D) CA de de' l (gridT e l) (grid1T e l) (fcT X C e u u' a b ξ ξ' cc)
    cutStd (nuE X C u' e i0') (m0E X C u u' e) Θ TP A₀
  have hJT := fun hBuilt => jointTensor_compact_test X C u u' e he (host_v D) CA de de' l (gridT e l) (grid1T e l)
    (fcT X C e u u' a b ξ ξ' cc) cutStd i0 i0' hi Θ TP A₀ sc νq hNu hpin hsc hBuilt
  have hLz := lZero_of_choice X C u u' sc i0 i0' FdN FdN' νq
  have hPt := ptSome_of (sOf (ITc X C u u' e he (host_v D) CA de de' l (gridT e l) (grid1T e l) (fcT X C e u u' a b ξ ξ' cc) cutStd i0' Θ TP (decayThreshold (|Cc| + |Cd| + |Ce|) D.R.k D.R.rS))) rfl
  have hRz := rZero_carrierInT X C u u' e he (host_v D) CA de de' l (gridT e l) (grid1T e l) (fcT X C e u u' a b ξ ξ' cc) cutStd
    (nuE X C u' e i0') (m0E X C u u' e) Θ TP A₀ sc i0 i0' hPRE
  exact carrierDataBuilt_of_towers X C Cb Cc C₆ u u' e he (host_v D) CA de de' l i0 i0' sc FdN FdN' νq jn a b ξ ξ' cc Θ TP A₀
    hN hty hl2 hΘ hDD hOk hw hw' hl1 hne hlen hLc hC6 hCA (thr Cc hCC) (sliceBudget_decayThreshold _ _) h hgap hok hA0 hAh hka hkb hsm
    hcap hJT hsc hPt hW hLz hRz (hE2 Θ TP A₀) hLe hC6e hCAe (thr Ce hCE) hi
end Formalism.L2.SG.Pf.CarrierXAll
