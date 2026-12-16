-- Prove2me | solution 1 for GlobalTheory.FinPl.ExtAllPf.ext_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T07:51:32.985451+00:00
-- url     : https://prove2.me/submissions/5e68984b-3b91-4d66-9b4b-6d85442525b6

import Mathlib
import Definitions.hex_55.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SmallPair
import Definitions.hex_2b.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DataAsCombinationsAtSplitPlacesProofStatement
import Definitions.hex_fa.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceChangeBaseVacuumHeisenbergCombinationStatement
import Definitions.hex_29.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceCombinationExtendByZeroOrthSumLineStatement
import Definitions.hex_86.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatIndLastKerRow
import Definitions.hex_57.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsThetaFunOSourceSliceStatement
import Definitions.hex_6d.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsThetaFunOTargetSliceOrthogonalSumStatement
import Definitions.hex_76.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtendByZeroLeftMemCoreLattice
import Definitions.hex_6b.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtendByZeroRightMemCoreLattice
import Definitions.hex_fb.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticeOrthogonalSumLineAtSplitPlaceStatement
import Definitions.hex_9b.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExtensionByZeroAtSplitPlacesProof
import Theorems.hex_72.hex_0d.Thm_P2M_GlobalTheory_FinPl_ExtAllPf_vac_zero__63c261b7f860
import Theorems.hex_14.hex_f4.Thm_P2M_GlobalTheory_FinPl_ExtAllPf_vac_at__4a49ddd6f3cd
import Theorems.hex_39.hex_dc.Thm_GlobalTheory_FinPl_ExtAllPf_combAt_extS
import Theorems.hex_c5.hex_a5.Thm_GlobalTheory_FinPl_ExtAllPf_combAt_extT
import Theorems.hex_c6.hex_4f.Thm_GlobalTheory_FinPl_ExtAllPf_comb_extS_slice
import Theorems.hex_7e.hex_b9.Thm_GlobalTheory_FinPl_ExtAllPf_comb_extT_slice
import Theorems.hex_8f.hex_42.Thm_GlobalTheory_FinPl_ExtAllPf_overAll_sb
import Theorems.hex_94.hex_7c.Thm_GlobalTheory_FinPl_ExtAllPf_overAll_chain
import Theorems.hex_49.hex_c5.Thm_GlobalTheory_FinPl_ExtAllPf_pres_of_allComb
import Theorems.hex_e1.hex_ed.Thm_GlobalTheory_FinPl_ExtAllPf_chainOp_sliceS
import Theorems.hex_50.hex_6c.Thm_GlobalTheory_FinPl_ExtAllPf_chainOp_sliceT
import Theorems.hex_b5.hex_6d.Thm_GlobalTheory_FinPl_ExtAllPf_vac_sliceS
import Theorems.hex_af.hex_66.Thm_GlobalTheory_FinPl_ExtAllPf_vac_sliceT
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_b6.hex_46.Thm_Formalism_FourierDecayAlt_P_LieListProducts_hsum
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_57.hex_63.Thm_Formalism_FourierDecayAlt_P_Qx4_Dec_mem
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_b5.hex_6c.Thm_Formalism_L2_Geo_FormsPkg_MjSat_all
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_a0.hex_81.Thm_Formalism_NormUnitaryCountingLemmas_NMul_comb
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_92.hex_a4.Thm_GlobalTheory_FinPl_ExtZero_comb_extS_slice
import Theorems.hex_8a.hex_8d.Thm_GlobalTheory_IdemModTwo_SplitAt_mem
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_15.hex_76.Thm_GlobalTheory_Orb_IsTestArchG_mem
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_96.hex_a4.Thm_GlobalTheory_T_dataAsCombinationsAtSplitPlaces_proof
import Theorems.hex_f9.hex_79.Thm_GlobalTheory_T_lattice_orthogonal_sum_line_at_split_place
import Theorems.hex_bc.hex_41.Thm_GlobalTheory_T_splitPlace_changeBaseVacuum_heisenbergCombination
import Theorems.hex_e7.hex_1f.Thm_GlobalTheory_T_splitPlace_combination_extendByZero_orthSum_line
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.SeeSaw ValuativeRel IsLocalRing GlobalTheory.FinPl
open GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData (lastKer)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl.ExtZero
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.ExtAllPf
set_option maxHeartbeats 2000000
namespace GlobalTheory.FinPl.ExtAllPf
theorem _root_.solution : ∀ D : D7, GlobalTheory.FinPl.ExtAll D := by
  intro D k _ _ _ _ ι p I P hP n n' _ _ _ _ ψ hψ S A L T o ζ hζ α α₀ β hsum LA LS LT ΛA ΛT hA hS hT hlat
  have hAC := GlobalTheory.T.dataAsCombinationsAtSplitPlaces_proof D
  have hO : ∀ x, P x → ∃ LL, OrthAt o LS LA LL x := by
    intro x hx
    obtain ⟨i, rfl⟩ := (hP.mem x).1 hx
    exact GlobalTheory.T.lattice_orthogonal_sum_line_at_split_place D k (p i) n' S A L o ζ hζ (α i) (α₀ i) (hsum i) (hP.unit i) LA LS (ΛA i) hA hS (hlat i).1
      (hlat i).2.1
  have hv : ∀ {U V : HSp D} {LU : Lat U} {LV : Lat V} {f : WO U V → ℂ}, Vac ψ U V LU LV P f →
      ∀ i, Vac ψ U V LU LV (· = (p i).v) f := fun hf i => vac_at' ((hP.mem _).2 ⟨i, rfl⟩) hf
  refine ⟨hO, fun Ψ c hc => ?_, fun Ψ c hc => ?_⟩
  · have hSB : ∀ i, Ψ i ∈ SB (Matrix n n' k) := fun i => overAll_sb I 0 _ (hc.2 0 (vac_zero' P)) i (hP.all i)
    choose d hd using fun i => (GlobalTheory.T.splitPlace_changeBaseVacuum_heisenbergCombination D k (p i) n n' ψ hψ (hP.unit i) A T (α i) (β i) LA LA LT LT hA hT hA
      hT).2 (Ψ i) (hSB i)
    have hext : ∀ i f₀, Vac ψ S T LS LT (· = (p i).v) f₀ → Over ψ (α₀ i) (β i) LS LT f₀ (tensCol (Ψ i) (vecInd (ΛT i)))
        (comb ψ S T (extS o T (d i)) f₀) := fun i => (GlobalTheory.T.splitPlace_combination_extendByZero_orthSum_line D k (p i) n n' ψ hψ (hP.unit i) S A L T o ζ hζ (α i)
      (α₀ i) (β i) (hsum i) LA LS LT (ΛA i) (ΛT i) hA hS hT (hlat i).1 (hlat i).2.1 (hlat i).2.2).1 (Ψ i) (d i) (hd i).1
      (hd i).2
    have presA := pres_of_allComb hAC hP hψ α β hA hT d (fun i => (hd i).1)
    have presS := pres_of_allComb hAC hP hψ α₀ β hS hT (fun i => extS o T (d i)) (fun i => combAt_extS o T (hd i).1)
    refine ⟨combAt_extS o T hc.1, fun f hf => ?_⟩
    have key : comb ψ S T (extS o T c) f = chainOp ψ S T (fun i => extS o T (d i)) I f := by
      funext t
      obtain ⟨⟨w, y⟩, rfl⟩ : ∃ q, (o.resS T).symm q = t := ⟨_, (o.resS T).symm_apply_apply t⟩
      rw [comb_extS_slice, chainOp_sliceS]
      have hfy := vac_sliceS o hA hS hT hO hf y
      have := (hAC k ι p I P hP n n' ψ hψ A T α β LA LT hA hT Ψ).2.1 _ _ _ (hc.2 _ hfy)
        (overAll_chain α β LA LT Ψ d (fun i => (hd i).2) presA I hP.nodup _ (hv hfy))
      exact congrFun this w
    rw [key]
    exact overAll_chain α₀ β LS LT _ _ hext presS I hP.nodup f (hv hf)
  · have hSB : ∀ i, Ψ i ∈ SB (Matrix n' n k) := fun i => overAll_sb I 0 _ (hc.2 0 (vac_zero' P)) i (hP.all i)
    choose d hd using fun i => (GlobalTheory.T.splitPlace_changeBaseVacuum_heisenbergCombination D k (p i) n' n ψ hψ (hP.unit i) T A (β i) (α i) LT LT LA LA hT hA hT
      hA).2 (Ψ i) (hSB i)
    have hext : ∀ i f₀, Vac ψ T S LT LS (· = (p i).v) f₀ → Over ψ (β i) (α₀ i) LT LS f₀ (tensRow (Ψ i) (dualInd (ΛT i)))
        (comb ψ T S (extT o T (d i)) f₀) := fun i => (GlobalTheory.T.splitPlace_combination_extendByZero_orthSum_line D k (p i) n n' ψ hψ (hP.unit i) S A L T o ζ hζ (α i)
      (α₀ i) (β i) (hsum i) LA LS LT (ΛA i) (ΛT i) hA hS hT (hlat i).1 (hlat i).2.1 (hlat i).2.2).2 (Ψ i) (d i) (hd i).1
      (hd i).2
    have presA := pres_of_allComb hAC hP hψ β α hT hA d (fun i => (hd i).1)
    have presS := pres_of_allComb hAC hP hψ β α₀ hT hS (fun i => extT o T (d i)) (fun i => combAt_extT o T (hd i).1)
    refine ⟨combAt_extT o T hc.1, fun f hf => ?_⟩
    have key : comb ψ T S (extT o T c) f = chainOp ψ T S (fun i => extT o T (d i)) I f := by
      funext t
      obtain ⟨⟨w, y⟩, rfl⟩ : ∃ q, (o.resT T).symm q = t := ⟨_, (o.resT T).symm_apply_apply t⟩
      rw [comb_extT_slice, chainOp_sliceT]
      have hfy := vac_sliceT o hA hS hT hO hf y
      have := (hAC k ι p I P hP n' n ψ hψ T A β α LT LA hT hA Ψ).2.1 _ _ _ (hc.2 _ hfy)
        (overAll_chain β α LT LA Ψ d (fun i => (hd i).2) presA I hP.nodup _ (hv hfy))
      exact congrFun this w
    rw [key]
    exact overAll_chain β α₀ LT LS _ _ hext presS I hP.nodup f (hv hf)
end GlobalTheory.FinPl.ExtAllPf
