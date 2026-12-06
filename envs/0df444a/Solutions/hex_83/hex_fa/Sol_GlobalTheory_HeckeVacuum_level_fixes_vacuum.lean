-- Prove2me | solution 1 for GlobalTheory.HeckeVacuum.level_fixes_vacuum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:29:52.815438+00:00
-- url     : https://prove2.me/submissions/388910b1-8fc5-40c4-a1bc-e1e6e090adb2

import Mathlib
import Definitions.hex_c7.hex_e0.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RealPoints
import Definitions.hex_f0.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentMulAddOneSubInverse
import Definitions.hex_df.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameAtOfUnrAt
import Definitions.hex_08.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilLatticeVacuumStabilizerSplittingCharacters
import Definitions.hex_15.hex_49.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualCoordLatticeOfSelfDualFrame
import Definitions.hex_30.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsUnramifiedEtaTildeOfOddExponentSum
import Definitions.hex_e1.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetTwoDiagBlocksProperties
import Definitions.hex_c6.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinPartMulIncAMem
import Definitions.hex_54.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ModulusUnramifiedCharDetHeckeDoubleCosetSplit
import Definitions.hex_a5.hex_09.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InvolutionSphericalHeckeAnti
import Definitions.hex_b8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLocalHomLatticeOfKeepsCompletedLattices
import Definitions.hex_38.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SqrtDivMulEqSqrtMul
import Theorems.hex_ae.hex_21.Thm_GlobalTheory_HeckeVacuum_twist_places_base
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_9c.hex_ba.Thm_Formalism_HC_Der_eta
import Theorems.hex_94.hex_8f.Thm_Formalism_IndefR_FWT_IsModelBaseFrameFamily_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_a7.hex_e3.Thm_GlobalTheory_EtaTildeOddParity_isEtaTilde_of_odd
import Theorems.hex_9b.hex_6f.Thm_GlobalTheory_Grow_ModGrowthExp_mul
import Theorems.hex_f4.hex_c0.Thm_GlobalTheory_Grow_ModGrowth_mul
import Theorems.hex_d1.hex_e7.Thm_GlobalTheory_HeckeGal_IsLAdicOf_inv
import Theorems.hex_4b.hex_08.Thm_GlobalTheory_HeckeGal_IsLAdicOf_mul
import Theorems.hex_14.hex_7a.Thm_GlobalTheory_InertParity_Ev_mul
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_InertParity_Ev_one
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_InertTrivial_Gen_mul
import Theorems.hex_e0.hex_da.Thm_GlobalTheory_LiftsToDetOne_mul
import Theorems.hex_bb.hex_cb.Thm_GlobalTheory_LiftsToDetOne_one
import Theorems.hex_b0.hex_d8.Thm_GlobalTheory_LiftsToSymplectic_mul
import Theorems.hex_ee.hex_9a.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_inv
import Theorems.hex_52.hex_44.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_mul
import Theorems.hex_44.hex_2b.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_inv
import Theorems.hex_61.hex_23.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_mul
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_mul
import Theorems.hex_c5.hex_c0.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_inv
import Theorems.hex_89.hex_51.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_mul
import Theorems.hex_fa.hex_0b.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_inv
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_mul
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_02.hex_54.Thm_GlobalTheory_NormSign_EvenSq_mul
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_be.hex_29.Thm_GlobalTheory_PairingLevels_Rep_one
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_18.hex_e1.Thm_GlobalTheory_PlaceDatum_idemSum_mul_self
import Theorems.hex_01.hex_89.Thm_GlobalTheory_PlaceVec_idemSum_mul_self
import Theorems.hex_e6.hex_57.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_mul
import Theorems.hex_cd.hex_c4.Thm_GlobalTheory_RatAut_IsRat_mul
import Theorems.hex_c8.hex_8c.Thm_GlobalTheory_RatAut_IsScalar_mul
import Theorems.hex_44.hex_ba.Thm_GlobalTheory_SDFrameLattice_isSelfDualC_of_isSDFrame
import Theorems.hex_2e.hex_43.Thm_GlobalTheory_SplitHecke_GInt_inv
import Theorems.hex_55.hex_56.Thm_GlobalTheory_SplitHecke_GInt_mul
import Theorems.hex_db.hex_a9.Thm_GlobalTheory_SplitHecke_Hk_mul
import Theorems.hex_ac.hex_8d.Thm_GlobalTheory_SplitHecke_IntM_mul
import Theorems.hex_5d.hex_21.Thm_GlobalTheory_SplitLinear_Law_inv
import Theorems.hex_e2.hex_91.Thm_GlobalTheory_SplitLinear_Law_mul
import Theorems.hex_6f.hex_09.Thm_GlobalTheory_StepLaw_ResAt_inv
import Theorems.hex_39.hex_45.Thm_GlobalTheory_StepLaw_ResAt_mul
import Theorems.hex_c8.hex_62.Thm_GlobalTheory_StepLaw_UnrOff_inv
import Theorems.hex_50.hex_7d.Thm_GlobalTheory_StepLaw_UnrOff_mul
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_9e.hex_5e.Thm_GlobalTheory_UnRep_FullReps_Bd_mul
import Theorems.hex_d5.hex_a1.Thm_GlobalTheory_VecInv_Stab_inv
import Theorems.hex_d1.hex_3a.Thm_GlobalTheory_VecInv_Stab_mul
import Theorems.hex_2f.hex_b8.Thm_GlobalTheory_VecInv_Stab_one
import Theorems.hex_e3.hex_0e.Thm_GlobalTheory_VecInv_TwoBlockDet_det_blocks
import Theorems.hex_4f.hex_10.Thm_GlobalTheory_VecInv_UnrOff_inv
import Theorems.hex_b5.hex_47.Thm_GlobalTheory_VecInv_UnrOff_mul
import Theorems.hex_34.hex_a6.Thm_GlobalTheory_VecInv_Vac_stab_vacuum
import Theorems.hex_c8.hex_60.Thm_GlobalTheory_VecInv_exists_det_int
import Theorems.hex_7d.hex_8e.Thm_GlobalTheory_VecInv_isDetAt_detAt
import Theorems.hex_02.hex_87.Thm_GlobalTheory_VecInv_mu_val
import Theorems.hex_4d.hex_18.Thm_GlobalTheory_VecInv_unrOff_mu
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_dc.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_mul
import Theorems.hex_6b.hex_ac.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Th_Sym_mul
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links
  Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj IsDedekindDomain NumberField Matrix
open Formalism.L2.NTheta (IsIdemAt IsHeckeElt)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.HeckeVacuum
open GlobalTheory.AdelicLatMove GlobalTheory.LocalLatStab
variable {D : D7} {S T : HSp D}
open GlobalTheory.VecInv
variable {T0 : Type} {L : LevCh D T0} {μ0 : T0}
variable (hL : L.Is μ0) (i : Fin D.R.m) {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D}
  {sS : D.what₂.Tau → Matrix (Fin (Vc D i).rank) (Fin (Vc D i).rank) ℂ}
  {sT : D.what₂.Tau → Matrix (Fin (Wc D i).rank) (Fin (Wc D i).rank) ℂ} {f₀ f : WO (Vc D i) (Wc D i) → ℂ}
  {om : GA D (Vc D i) × GA D (Wc D i) →* Module.End ℂ (WO (Vc D i) (Wc D i) → ℂ)}
  (hv : IsThPVecOf ψ θ (Vc D i) (Wc D i) sS sT (L.ΛV i) (L.ΛW i) (L.βV i) (L.βW i) L.Pg (L.Q μ0) (L.xiR μ0) f₀ f)
include hL hv
namespace GlobalTheory.HeckeVacuum
theorem _root_.solution
    (hW : IsWeilDatumO ψ (Vc D i) (Wc D i) (L.mu μ0 ((i : ℕ) + 1)) (L.mu μ0 ((i : ℕ) + 1) * L.eta⁻¹) om)
    {κ : GA D (Wc D i)} (hκ : κ ∈ levG (Wc D i) (L.βW i) (L.datWp i L.triv)) : om (1, κ) f₀ = f₀ := by
  have rV : (Vc D i).rank = D.R.r + D.R.t := D.sp.V_rank _ (Nat.le_add_left _ _) i.2
  have rW : (Wc D i).rank = D.R.r := D.sp.W_rank _ (Nat.le_add_left _ _) i.2
  have hη : GlobalTheory.WeilParts.IsEtaTilde D L.eta :=
    GlobalTheory.EtaTildeOddParity.isEtaTilde_of_odd D _ _ hL.eta L.C.isEta _ _ _ hW.resS hW.resT (by
      rw [rV, rW]
      obtain ⟨c, hc⟩ := D.R.t_odd
      exact ⟨D.R.r + c, by omega⟩)
  obtain ⟨hvac, e, he, -⟩ := hv
  have hee := GlobalTheory.PlaceVec.idemSum_mul_self he
  have hP := fun PP => @Finset.mem_union _ (Classical.decEq _) L.Pg (L.Q μ0) PP
  obtain ⟨u1, u2⟩ := unrOff_mu hL μ0 i hP (by convert he)
  have sW : finE (Wc D i) κ ∈ St (L.βW i) := parLev_St hκ.2.1
  have h0 := GlobalTheory.VecInv.Vac.stab_vacuum D ψ _ _ _ _ _ _ om hW
    (GlobalTheory.SDFrameLattice.isSelfDualC_of_isSDFrame D _ _ _ _ (hL.βV i))
    (GlobalTheory.SDFrameLattice.isSelfDualC_of_isSDFrame D _ _ _ _ (hL.βW i)) ⟨_, hη⟩ _ _ (hL.βV i).choose_spec.1
    (hL.βW i).choose_spec.1 _ e hee he u1 (u1.mul u2.inv) 1 κ (Stab.one _ _) ⟨hκ.1, sW⟩ f₀ hvac.2.theta hvac.2.lat
  obtain ⟨aW, haW, hrW⟩ := exists_det_int sW
  obtain ⟨mW, -⟩ := mu_val hL μ0 i hP (by convert he) (detAt e hee _ κ) _ aW _ (isDetAt_detAt e hee _ κ) haW
    fun PP _ => hrW PP
  have hr : rTup (L.βW i) (L.datWp i L.triv) (finE (Wc D i) κ) = 1 := Subgroup.mem_bot.1 hκ.2.2
  rw [h0, splitFacO, map_one, map_one, inv_one, one_mul, mW, twist_places_base hL, Finset.prod_empty, mul_one,
    Finset.prod_eq_one, Units.val_one, one_smul]
  intro PP h
  have h1 : upperLeftBlock (r_le_rank_Wc i) (redFn (L.βW i) PP (finE (Wc D i) κ)) = 1 := congrFun hr ⟨PP, h⟩
  rw [← (GlobalTheory.VecInv.TwoBlockDet.det_blocks _ _ _ 0 (r_le_rank_Wc i) _).2.2 rW, h1, map_one, map_one, inv_one]
end GlobalTheory.HeckeVacuum
