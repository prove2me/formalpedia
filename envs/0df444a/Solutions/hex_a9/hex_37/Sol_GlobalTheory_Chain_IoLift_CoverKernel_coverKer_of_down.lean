-- Prove2me | solution 1 for GlobalTheory.Chain.IoLift.CoverKernel.coverKer_of_down
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T19:01:36.372476+00:00
-- url     : https://prove2.me/submissions/3a9c095b-567d-40cc-a84d-d06ea9f52498

import Mathlib
import Definitions.hex_75.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteSupport
import Definitions.hex_10.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivedAdjoint
import Definitions.hex_5b.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CoverKerOfDown
import Theorems.hex_fe.hex_ca.Thm_GlobalTheory_Chain_IoLift_CoverKernel_adjRule_of_pair
import Theorems.hex_a8.hex_14.Thm_GlobalTheory_Chain_IoLift_CoverKernel_invRule_of_pair
import Theorems.hex_56.hex_f1.Thm_GlobalTheory_Chain_IoLift_CoverKernel_pairSum_apply
import Theorems.hex_93.hex_ab.Thm_GlobalTheory_Chain_IoLift_CoverKernel_contr_map_left
import Theorems.hex_a0.hex_11.Thm_GlobalTheory_Chain_IoLift_CoverKernel_contr_map_right
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_a4.hex_48.Thm_GlobalTheory_Grow_IsQuotIntL1_add
import Theorems.hex_ea.hex_2c.Thm_GlobalTheory_Grow_IsQuotIntL1_smul
import Theorems.hex_49.hex_5d.Thm_GlobalTheory_Grow_IsQuotIntL1_zero
import Theorems.hex_61.hex_dd.Thm_GlobalTheory_Grow_ModGrowthExp_add
import Theorems.hex_e3.hex_a4.Thm_GlobalTheory_Grow_ModGrowth_add
import Theorems.hex_0c.hex_49.Thm_GlobalTheory_Grow_RapidDec_add
import Theorems.hex_af.hex_f2.Thm_GlobalTheory_Grow_RapidDec_smul
import Theorems.hex_72.hex_cc.Thm_GlobalTheory_Grow_RapidDec_zero
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_1f.hex_7d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_KTypeExtension_rep_mem_kFin
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_08.hex_2c.Thm_GlobalTheory_Size_RapidDecSm_add
import Theorems.hex_fa.hex_91.Thm_GlobalTheory_Size_RapidDecSm_smul
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
import Theorems.hex_61.hex_9b.Thm_UpperTheory_MU_add
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


section
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open Matrix MeasureTheory GlobalTheory.Chain GlobalTheory.Chain.RealIt
open GlobalTheory.IndefiniteRowSideFullHecke.KTypeExtension (kFin KVec KMap maxCpt rep_mem_kFin)
open scoped TensorProduct InnerProductSpace Classical
open GlobalTheory.Chain.IoLift
open GlobalTheory.RealPar.DerivedAdjoint
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Chain.IoLift.CoverKernel
variable {p q r s : ℕ}
private theorem inner_eq_inner_of_eq_on_spanning {V W : Type} [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] {S : Set V} (hS : Submodule.span ℂ S = ⊤) (f g k l : V →ₗ[ℂ] W)
    (h : ∀ x ∈ S, ∀ w ∈ S, ⟪f x, g w⟫_ℂ = ⟪k x, l w⟫_ℂ) (x w : V) : ⟪f x, g w⟫_ℂ = ⟪k x, l w⟫_ℂ := by
  have hx : x ∈ Submodule.span ℂ S := by
    rw [hS]
    exact Submodule.mem_top
  have hw : w ∈ Submodule.span ℂ S := by
    rw [hS]
    exact Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem x hxS =>
    induction hw using Submodule.span_induction with
    | mem w hwS => exact h x hxS w hwS
    | zero => simp
    | add a b _ _ ha hb => simp only [map_add, inner_add_right, ha, hb]
    | smul c a _ ha => simp only [map_smul, inner_smul_right, ha]
  | zero => simp
  | add a b _ _ ha hb => simp only [map_add, inner_add_left, ha, hb]
  | smul c a _ ha => simp only [map_smul, inner_smul_left, ha]
end GlobalTheory.Chain.IoLift.CoverKernel
end
end

set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open Matrix MeasureTheory GlobalTheory.Chain GlobalTheory.Chain.RealIt
open GlobalTheory.IndefiniteRowSideFullHecke.KTypeExtension (kFin KVec KMap maxCpt rep_mem_kFin)
open scoped TensorProduct InnerProductSpace Classical
open GlobalTheory.Chain.IoLift
open GlobalTheory.RealPar.DerivedAdjoint
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Chain GlobalTheory.Chain.IoLift GlobalTheory.Chain.IoLift.CoverKernel
variable {p q r s : ℕ}
namespace GlobalTheory.Chain.IoLift.CoverKernel
theorem _root_.solution : ∀ (X : ProvA) (p q r s : ℕ) (lam : Ix p q → ℚ) (lam' : Ix r s → ℚ), Formalism.MainNotions.SchurIrreducible.ARiiiDown X lam lam' → Formalism.MainNotions.SchurIrreducible.IrrGK (X.ds p q lam).HK → UnitaryImage p q r s → FiniteSupport p q (X.ds r s lam') → TensorForm → CoverKer p q (X.ds r s lam').HK := by
  intro X p q r s lam lam' hD hIrr hU hF hT Z₁ Z₂ _ _ _ _ B₁ B₂ h₁ h₂ hne
  unfold Formalism.MainNotions.SchurIrreducible.ARiiiDown at hD
  unfold Formalism.MainNotions.SchurIrreducible.IrrGK at hIrr
  unfold UnitaryImage at hU
  unfold FiniteSupport at hF
  unfold TensorForm at hT

  have hB : IsCoverPair (X.ds r s lam').HK (pairSum B₁ B₂) := by
    constructor
    · intro Y hY P P' y y'
      simp only [pairSum_apply, WithLp.prod_inner_apply]
      linear_combination h₁.skew Y hY P P' y y' + h₂.skew Y hY P P' y y'
    · intro Y hY P y
      rw [pairSum_apply, pairSum_apply, ← WithLp.toLp_add, Prod.mk_add_mk, h₁.inv Y hY P y,
        h₂.inv Y hY P y, Prod.mk_zero_zero, WithLp.toLp_zero]

  obtain ⟨A, j, B', hj, hjB, hspan, hB'act⟩ := hU _ _ (pairSum B₁ B₂) (adjRule_of_pair hB)
  have hinv' : InvRule (X.ds r s lam').HK B' := by
    intro Y P y
    apply hj
    rw [hjB, hjB]
    exact invRule_of_pair hB Y P y

  obtain ⟨hsep, hfac⟩ := hT (Pol p q r s) A.M.V (X.ds r s lam').HK.V (X.ds r s lam').U.H
    (X.ds r s lam').ι (X.ds r s lam').ι_inj
  obtain ⟨f, hf⟩ := hfac B' (hF A.M.V B' hinv')
  have hint1 : ∀ Y : Mat p q,
      f ∘ₗ (X.fock p q r s).act1 Y = TensorProduct.map (A.M.act Y) LinearMap.id ∘ₗ f := by
    intro Y
    refine LinearMap.ext fun P => ?_
    rw [← sub_eq_zero]
    refine hsep _ fun y => ?_
    rw [map_sub, sub_eq_zero, LinearMap.comp_apply, LinearMap.comp_apply, contr_map_left, hf, hf]
    exact hB'act Y P y
  have hint2 : ∀ Y : Mat r s,
      f ∘ₗ (X.fock p q r s).act2 Y = TensorProduct.map LinearMap.id ((X.ds r s lam').HK.act Y) ∘ₗ f := by
    intro Y
    refine LinearMap.ext fun P => ?_
    rw [← sub_eq_zero]
    refine hsep _ fun y => ?_
    rw [map_sub, sub_eq_zero, LinearMap.comp_apply, LinearMap.comp_apply, contr_map_right, hf, hf]
    exact hinv' Y P y
  have hψ : ∀ P y, WithLp.ofLp (j (B' P y)) = (B₁ P y, B₂ P y) := by
    intro P y
    rw [hjB, pairSum_apply, WithLp.ofLp_toLp]
  have hfne : f ≠ 0 := by
    intro hf0
    apply hne
    refine LinearMap.ext fun P => LinearMap.ext fun y => ?_
    have h0 : B' P y = 0 := by rw [← hf, hf0, LinearMap.zero_apply, map_zero]
    have h1 := hψ P y
    rw [h0, map_zero, WithLp.ofLp_zero] at h1
    obtain ⟨e1, -⟩ := Prod.mk.inj (h1.symm.trans Prod.mk_zero_zero.symm)
    rw [LinearMap.zero_apply, LinearMap.zero_apply]
    exact e1
  have hIW : Formalism.BasicNotions.TH.IsIntw (X.fock p q r s) A.M (X.ds r s lam').HK f := by
    unfold Formalism.BasicNotions.TH.IsIntw
    exact ⟨hint1, hint2⟩

  obtain ⟨⟨N, -, e, he, hrange⟩, -⟩ := hD A f hIW hfne
  have memN : ∀ P y, B' P y ∈ N := by
    intro P y
    have hP : f P ∈ LinearMap.range (TensorProduct.map N.subtype LinearMap.id) := by
      rw [← hrange]
      exact LinearMap.mem_range_self f P
    obtain ⟨t, ht⟩ := LinearMap.mem_range.mp hP
    rw [← hf, ← ht, contr_map_left]
    exact (contr (X.ds r s lam').ι y t).2

  let ψ₁ : A.M.V →ₗ[ℂ] Z₁ :=
    LinearMap.fst ℂ Z₁ Z₂ ∘ₗ (WithLp.linearEquiv 2 ℂ (Z₁ × Z₂)).toLinearMap ∘ₗ j
  let ψ₂ : A.M.V →ₗ[ℂ] Z₂ :=
    LinearMap.snd ℂ Z₁ Z₂ ∘ₗ (WithLp.linearEquiv 2 ℂ (Z₁ × Z₂)).toLinearMap ∘ₗ j
  have hψ₁ : ∀ P y, ψ₁ (B' P y) = B₁ P y := fun P y => congrArg Prod.fst (hψ P y)
  have hψ₂ : ∀ P y, ψ₂ (B' P y) = B₂ P y := fun P y => congrArg Prod.snd (hψ P y)

  have hsesq : ∀ (Y : Mat p q) (x w : A.M.V),
      ⟪ψ₁ (A.M.act Y x), ψ₁ w⟫_ℂ = ⟪ψ₁ x, ψ₁ (A.M.act (adjZ Y) w)⟫_ℂ := by
    intro Y
    refine inner_eq_inner_of_eq_on_spanning hspan (ψ₁ ∘ₗ A.M.act Y) ψ₁ ψ₁ (ψ₁ ∘ₗ A.M.act (adjZ Y)) ?_
    rintro _ ⟨P, y, rfl⟩ _ ⟨P', y', rfl⟩
    simp only [LinearMap.comp_apply]
    rw [← hB'act, ← hB'act]
    simp only [hψ₁]
    exact adjRule_of_pair h₁ Y P P' y y'
  have hstab : ∀ (Y : Mat p q) (x : A.M.V), ψ₁ x = 0 → ψ₁ (A.M.act Y x) = 0 := by
    intro Y x hx
    have h1 := hsesq Y x (A.M.act Y x)
    rw [hx, inner_zero_left] at h1
    exact inner_self_eq_zero.mp h1

  let N' : Submodule ℂ (X.ds p q lam).HK.V := (LinearMap.ker ψ₁).comap (N.subtype ∘ₗ e.toLinearMap)
  have hN'st : ∀ (Y : Mat p q), ∀ x ∈ N', (X.ds p q lam).HK.act Y x ∈ N' := by
    intro Y x hx
    have hx' : ψ₁ ((e x : N) : A.M.V) = 0 := hx
    show ψ₁ ((e ((X.ds p q lam).HK.act Y x) : N) : A.M.V) = 0
    rw [he]
    exact hstab Y _ hx'
  rcases hIrr.2 N' hN'st with hbot | htop
  · intro n a b hsum
    have hwN : ∑ i, B' (a i) (b i) ∈ N := Submodule.sum_mem _ fun i _ => memN (a i) (b i)
    have h1 : ψ₁ (∑ i, B' (a i) (b i)) = 0 := by
      rw [map_sum]
      simp only [hψ₁]
      exact hsum
    have hz : e.symm ⟨_, hwN⟩ ∈ N' := by
      show ψ₁ ((e (e.symm ⟨_, hwN⟩) : N) : A.M.V) = 0
      rw [LinearEquiv.apply_symm_apply]
      exact h1
    rw [hbot, Submodule.mem_bot] at hz
    have h0 : ∑ i, B' (a i) (b i) = 0 := by
      have h3 := congrArg e hz
      rw [LinearEquiv.apply_symm_apply, map_zero] at h3
      exact congrArg Subtype.val h3
    have h2 := congrArg ψ₂ h0
    rw [map_sum, map_zero] at h2
    simp only [hψ₂] at h2
    exact h2
  · exfalso
    apply hne
    refine LinearMap.ext fun P => LinearMap.ext fun y => ?_
    rw [LinearMap.zero_apply, LinearMap.zero_apply, ← hψ₁]
    have hz : e.symm ⟨_, memN P y⟩ ∈ N' := by
      rw [htop]
      exact Submodule.mem_top
    have h1 : ψ₁ ((e (e.symm ⟨_, memN P y⟩) : N) : A.M.V) = 0 := hz
    rw [LinearEquiv.apply_symm_apply] at h1
    exact h1
end GlobalTheory.Chain.IoLift.CoverKernel
