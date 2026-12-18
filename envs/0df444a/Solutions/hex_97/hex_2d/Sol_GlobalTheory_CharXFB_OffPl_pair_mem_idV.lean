-- Prove2me | solution 1 for GlobalTheory.CharXFB.OffPl.pair_mem_idV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T20:32:24.719987+00:00
-- url     : https://prove2.me/submissions/24e7b0c1-4ed7-41f8-b892-687188d4b86a

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_b0.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MxAtOfMemDepLat
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
import Definitions.hex_1c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FractionalIdealCompletionPropertiesAtPlace
import Definitions.hex_1a.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PeriodIdealZpowCompletionAdeleConjIff
import Definitions.hex_ad.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LineVectorPairingMemInverseIdealCompletion
import Definitions.hex_66.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemMulInvIff
import Definitions.hex_df.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ModulusIdealOffS0Trivial
import Definitions.hex_4f.hex_52.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PsiEOffS0ColumnPair
import Theorems.hex_1b.hex_2b.Thm_GlobalTheory_CharXFB_OffPl_latO_maps_at
import Theorems.hex_9a.hex_e1.Thm_GlobalTheory_CharXFB_OffPl_hA_smul_left
import Theorems.hex_cc.hex_a5.Thm_GlobalTheory_CharXFB_OffPl_hA_smul_right
import Theorems.hex_05.hex_24.Thm_GlobalTheory_CharXFB_OffPl_hA_mem_intAt
import Theorems.hex_20.hex_26.Thm_GlobalTheory_CharXFB_OffPl_conjFI_AA_inv
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_b2.hex_76.Thm_Formalism_ELL_FormalGroupCubeJets_step1
import Theorems.hex_65.hex_a1.Thm_Formalism_ELL_FormalGroupCubeJets_step2
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_bd.hex_8d.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_key
import Theorems.hex_6a.hex_ff.Thm_Formalism_FourierDecayAlt_P_B2x2_map_ne_zero
import Theorems.hex_17.hex_74.Thm_Formalism_FourierDecayAlt_P_B2x9_key
import Theorems.hex_21.hex_75.Thm_Formalism_FourierDecayAlt_P_FourTermExpansion_key
import Theorems.hex_71.hex_96.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_B_step1
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_b9.hex_77.Thm_Formalism_FourierDecayAlt_P_LongWeylElement_key
import Theorems.hex_92.hex_47.Thm_Formalism_FourierDecayAlt_P_NFRadRedLocSec_key
import Theorems.hex_15.hex_f7.Thm_Formalism_FourierDecayAlt_P_QuantumMinorExpansion_step1
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_e3.hex_1d.Thm_Formalism_FourierDecayAlt_P_S3x8_key
import Theorems.hex_76.hex_bd.Thm_Formalism_FourierDecayAlt_P_StandardCharacterExists_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_6a.hex_e2.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_Orb_key
import Theorems.hex_3b.hex_c3.Thm_Formalism_FourierDecayAlt_P_WordNormLpLemmas_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_27.hex_8f.Thm_Formalism_IndefR_Fin_cA_cA
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_d9.hex_34.Thm_Formalism_L2_SG_Pf_unitaryCongruence_hA_smul_left
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_1f.hex_a5.Thm_Formalism_L2_Th1_B_Jets_step1
import Theorems.hex_a4.hex_ea.Thm_Formalism_L2_Th1_B_Jets_step2
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_e8.hex_6e.Thm_GlobalTheory_AdIsom_hA_smul_left
import Theorems.hex_11.hex_62.Thm_GlobalTheory_AdIsom_hA_smul_right
import Theorems.hex_e3.hex_fb.Thm_GlobalTheory_BesselCompare_hA_smul_right
import Theorems.hex_91.hex_6a.Thm_GlobalTheory_ChiGrid_StairConj_conj_AA_and_stA
import Theorems.hex_a2.hex_9c.Thm_GlobalTheory_DualPairCheck_cA_cA
import Theorems.hex_e4.hex_47.Thm_GlobalTheory_FinPl_LatMem_mem_idAt_iff
import Theorems.hex_10.hex_0a.Thm_GlobalTheory_FinPl_Model_mem_idAt_iff
import Theorems.hex_57.hex_e5.Thm_GlobalTheory_FinPl_SplitApprox_cA_cA
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_d4.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_SymplecticTensorMeasures_cA_cA
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_b5.hex_38.Thm_GlobalTheory_KeyLemmaTwo_key
import Theorems.hex_ec.hex_2a.Thm_GlobalTheory_LatVac_cA_cA
import Theorems.hex_66.hex_7d.Thm_GlobalTheory_LineDual_idV_mem_idAt
import Theorems.hex_4f.hex_e4.Thm_GlobalTheory_MovedIdem_cA_cA
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_6d.hex_9f.Thm_GlobalTheory_RootExch_cA_cA
import Theorems.hex_ac.hex_71.Thm_GlobalTheory_SW_TransComp_key
import Theorems.hex_2f.hex_52.Thm_GlobalTheory_SeeSaw_cA_cA
import Theorems.hex_1c.hex_86.Thm_GlobalTheory_SeeSaw_conjFI_AA
import Theorems.hex_bb.hex_31.Thm_GlobalTheory_SeeSaw_idV_cA_iff
import Theorems.hex_dd.hex_42.Thm_GlobalTheory_SeeSaw_idV_props
import Theorems.hex_ee.hex_6d.Thm_GlobalTheory_SplitCentral_cA_cA
import Theorems.hex_d7.hex_71.Thm_GlobalTheory_SplitDualLat_cA_cA
import Theorems.hex_d6.hex_18.Thm_GlobalTheory_UnitaryHeckeBaseChange_IsIndicator_idem
import Theorems.hex_4e.hex_90.Thm_GlobalTheory_UnitaryHeckeBaseChange_cA_cA
import Theorems.hex_2f.hex_0c.Thm_GlobalTheory_VacInert_cA_cA
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key
import Theorems.hex_80.hex_bb.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimC_key
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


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
open GlobalTheory.CharXFB
noncomputable section
open GlobalTheory GlobalTheory.CharXFB GlobalTheory.CharXFB.OffPl
variable {D : D7}
open GlobalTheory.SeeSaw (idV FI conjFI)
namespace GlobalTheory.CharXFB.OffPl
theorem _root_.solution (ψ : AddChar (AF D.host.F) ℂ) (hψ : IsStdChar D ψ (-1)) {S T : HSp D} {ΛS : Lat S} {ΛT : Lat T}
    (sdS : IsSelfDualC S ΛS) (sdT : IsSelfDualC T ΛT) {u : WO S T}
    (hu : u ∈ latO S T (ΛS : Set _) (ΛT : Set _) fun _ => True) {v : GlobalTheory.FinPl.Pl D} {yS : Fin S.rank → AE D}
    {yT : Fin T.rank → AE D} {𝔟S 𝔟T : FI D} (h𝔟S : 𝔟S ≠ 0) (h𝔟T : 𝔟T ≠ 0)
    (hyS : ∀ t ∈ idV 𝔟S v, t • yS ∈ latV S ΛS (· = v)) (hyT : ∀ r ∈ idV 𝔟T v, r • yT ∈ latV T ΛT (· = v)) :
    GlobalTheory.FinPlLoc.idem D (· = v) * hA T yT (u *ᵥ yS) ∈
      idV (1 * 𝔟T⁻¹ * ((D.host.AAbar : FI D)⁻¹)⁻¹ * (conjFI D 𝔟S)⁻¹) v := by
  obtain ⟨h1, h2, -, -, -, -, h7⟩ := GlobalTheory.SeeSaw.idV_props D ψ hψ v
  have hAb : (D.host.AAbar : FI D) ≠ 0 := by
    rw [← GlobalTheory.SeeSaw.conjFI_AA]
    exact (map_ne_zero (conjFI D)).2 (GlobalTheory.ChiGrid.StairConj.conj_AA_and_stA D).1.1
  have hX : GlobalTheory.FinPlLoc.idem D (· = v) * hA T yT (u *ᵥ yS) ∈ idAt D (· = v) :=
    Ideal.mul_mem_right _ _ (GlobalTheory.FinPlLoc.idem_mem_idAt _)
  have key : ∀ r ∈ idV 𝔟T v, ∀ s ∈ idV (D.host.AA : FI D)⁻¹ v, ∀ t ∈ idV 𝔟S v,
      r * (cA D s * (cA D t * hA T yT (u *ᵥ yS))) ∈ intAt D (· = v) := by
    intro r hr s hs t ht
    have e2 : u *ᵥ (t • yS) ∈ latA T ΛT (· = v) := latO_maps_at sdS hu (hyS t ht)
    have e3 : s • (u *ᵥ (t • yS)) ∈ latV T ΛT (· = v) := ((h7 T ΛT _).1 e2).2 s hs
    have e4 := hA_mem_intAt sdT (hyT r hr) e3
    rwa [hA_smul_left, hA_smul_right, Matrix.mulVec_smul, hA_smul_right] at e4
  have step1 : ∀ s ∈ idV (D.host.AA : FI D)⁻¹ v, ∀ t ∈ idV 𝔟S v,
      cA D s * (cA D t * (GlobalTheory.FinPlLoc.idem D (· = v) * hA T yT (u *ᵥ yS))) ∈ idV (1 * 𝔟T⁻¹) v := by
    intro s hs t ht
    have hmem := Ideal.mul_mem_left _ (cA D s) (Ideal.mul_mem_left _ (cA D t) hX)
    refine (h2 𝔟T 1 h𝔟T one_ne_zero _ hmem).1 fun r hr => ?_
    have hr' := (GlobalTheory.FinPlLoc.mem_idAt_iff _ r).1 (GlobalTheory.LineDual.idV_mem_idAt hr)
    have e : cA D s * (cA D t * (GlobalTheory.FinPlLoc.idem D (· = v) * hA T yT (u *ᵥ yS))) * r =
        r * (cA D s * (cA D t * hA T yT (u *ᵥ yS))) := by
      calc _ = cA D s * (cA D t * hA T yT (u *ᵥ yS)) * (GlobalTheory.FinPlLoc.idem D (· = v) * r) := by ring
        _ = _ := by rw [hr']; ring
    rw [e]
    exact (h1 _).2 (key r hr s hs t ht)
  have step2 : ∀ t ∈ idV 𝔟S v,
      cA D t * (GlobalTheory.FinPlLoc.idem D (· = v) * hA T yT (u *ᵥ yS)) ∈ idV (1 * 𝔟T⁻¹ * ((D.host.AAbar : FI D)⁻¹)⁻¹) v := by
    intro t ht
    have hmem := Ideal.mul_mem_left _ (cA D t) hX
    refine (h2 _ _ (inv_ne_zero hAb) (mul_ne_zero one_ne_zero (inv_ne_zero h𝔟T)) _ hmem).1 fun a ha => ?_
    have hs : cA D a ∈ idV (D.host.AA : FI D)⁻¹ v := by
      rw [GlobalTheory.SeeSaw.idV_cA_iff D v, GlobalTheory.SeeSaw.cA_cA, conjFI_AA_inv]; exact ha
    have := step1 (cA D a) hs t ht
    rw [GlobalTheory.SeeSaw.cA_cA] at this
    rw [mul_comm _ a]; exact this
  have hcS : conjFI D 𝔟S ≠ 0 := (map_ne_zero (conjFI D)).2 h𝔟S
  refine (h2 _ _ hcS (mul_ne_zero (mul_ne_zero one_ne_zero (inv_ne_zero h𝔟T)) (inv_ne_zero (inv_ne_zero hAb))) _ hX).1
    fun a ha => ?_
  have ht : cA D a ∈ idV 𝔟S v := by
    rw [GlobalTheory.SeeSaw.idV_cA_iff D v, GlobalTheory.SeeSaw.cA_cA]; exact ha
  have := step2 (cA D a) ht
  rw [GlobalTheory.SeeSaw.cA_cA] at this
  rw [mul_comm _ a]; exact this
end GlobalTheory.CharXFB.OffPl
