-- Prove2me | solution 1 for GlobalTheory.Orb.hasQuotInt_tensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T10:28:46.927631+00:00
-- url     : https://prove2.me/submissions/46aec0c9-74b7-426d-886b-9ec9c9a78980

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_92.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasOrbIntTensorOfHasOrbInt
import Theorems.hex_d9.hex_5c.Thm_GlobalTheory_Orb_hasQuotInt_indicator_mul
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_5b.hex_60.Thm_Formalism_FrobeniusOrbits_Galois_exists_lift
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_14.hex_3e.Thm_GlobalTheory_AdelicU_IsRestrictedProd_isMulRightInvariant
import Theorems.hex_3c.hex_76.Thm_GlobalTheory_AdelicU_embOverOf_val
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_31.hex_c3.Thm_GlobalTheory_RestrMeas_IsCylProd_integral_tensor_indicator
import Theorems.hex_47.hex_dc.Thm_GlobalTheory_RestrMeas_IsHaarProd_isMulRightInvariant
import Theorems.hex_47.hex_07.Thm_GlobalTheory_RestrMeas_finprod_eq_prod_of_mem
import Theorems.hex_35.hex_bf.Thm_GlobalTheory_RestrMeas_finprod_eq_zero_of_notMem
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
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
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.AdelicU.embOverOf_val
attribute [local simp] GlobalTheory.AdelicU.heightGL_one
attribute [local simp] GlobalTheory.AdelicU.height_one
attribute [local simp] GlobalTheory.AdelicU.infEmb_tmul
attribute [local simp] GlobalTheory.AdelicU.restrictedEquiv_apply
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.IndefiniteRowSideFullHecke.InvariantRadonFibre.fibreIntegral_mk
attribute [local simp] GlobalTheory.LocalLattice.hermPairing_apply
attribute [local simp] GlobalTheory.RestrMeas.normHaar_self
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



set_option autoImplicit false
open MeasureTheory Set Filter GlobalTheory.AutomorphicL2Unitary GlobalTheory.RestrMeas
open scoped ENNReal NNReal Topology Pointwise
noncomputable section
open GlobalTheory GlobalTheory.Orb
variable {X W V : Type} {Ya : W → Type} {Yf : V → Type} [Fintype W] [Countable V]
  [Group X] [MeasurableSpace X] [TopologicalSpace X] [IsTopologicalGroup X]
  [SecondCountableTopology X] [BorelSpace X] [LocallyCompactSpace X] [T2Space X]
  [∀ w, Group (Ya w)] [∀ w, MeasurableSpace (Ya w)] [∀ w, TopologicalSpace (Ya w)] [∀ w, IsTopologicalGroup (Ya w)]
  [∀ w, SecondCountableTopology (Ya w)] [∀ w, BorelSpace (Ya w)] [∀ w, LocallyCompactSpace (Ya w)]
  [∀ w, T2Space (Ya w)]
  [∀ v, Group (Yf v)] [∀ v, MeasurableSpace (Yf v)] [∀ v, TopologicalSpace (Yf v)] [∀ v, IsTopologicalGroup (Yf v)]
  [∀ v, SecondCountableTopology (Yf v)] [∀ v, BorelSpace (Yf v)] [∀ v, LocallyCompactSpace (Yf v)]
  [∀ v, T2Space (Yf v)]
  {pa : ∀ w, X →* Ya w} {pf : ∀ v, X →* Yf v} {K : ∀ v, Subgroup (Yf v)} {μa : ∀ w, Measure (Ya w)}
  {μf : ∀ v, Measure (Yf v)} {μ : Measure X} {T : Subgroup X} {Ta : ∀ w, Subgroup (Ya w)} {Tf : ∀ v, Subgroup (Yf v)}
  {qa : ∀ w, T →* Ta w} {qf : ∀ v, T →* Tf v} {dta : ∀ w, Measure (Ta w)} {dtf : ∀ v, Measure (Tf v)} {dt : Measure T}
namespace GlobalTheory.Orb
theorem _root_.solution (hX : IsRestrGroup pa pf K) (hμ : IsHaarProd pa pf K μa μf μ) (hT : IsClosed (T : Set X))
    (hTa : ∀ w, IsClosed (Ta w : Set (Ya w))) (hTf : ∀ v, IsClosed (Tf v : Set (Yf v)))
    (ea : ∀ w (t : T), (qa w t : Ya w) = pa w t) (ef : ∀ v (t : T), (qf v t : Yf v) = pf v t)
    (hR : IsRestrGroup qa qf fun v => (K v).subgroupOf (Tf v))
    (hdt : IsHaarProd qa qf (fun v => (K v).subgroupOf (Tf v)) dta dtf dt)
    [∀ w, (dta w).IsMulRightInvariant] [∀ v, (dtf v).IsMulRightInvariant]
    {φa : ∀ w, Ya w → ℂ} {φf : ∀ v, Yf v → ℂ} {ca : W → ℂ} {cf : V → ℂ}
    (ia : ∀ w, LeftInv (Ta w) (φa w)) (jf : ∀ v, LeftInv (Tf v) (φf v))
    (ha : ∀ w, HasQuotInt (Ta w) (dta w) (μa w) (φa w) (ca w))
    (hf : ∀ v, HasQuotInt (Tf v) (dtf v) (μf v) (φf v) (cf v))
    (h1 : ∀ᶠ v in cofinite, φf v = ((Tf v : Set (Yf v)) * (K v : Set (Yf v))).indicator 1) :
    (∀ᶠ v in cofinite, cf v = 1) ∧
      HasQuotInt T dt μ (fun x => (∏ w, φa w (pa w x)) * ∏ᶠ v, φf v (pf v x)) ((∏ w, ca w) * ∏ᶠ v, cf v) := by
  classical
  haveI : LocallyCompactSpace T := hT.locallyCompactSpace
  haveI : ∀ w, LocallyCompactSpace (Ta w) := fun w => (hTa w).locallyCompactSpace
  haveI : ∀ v, LocallyCompactSpace (Tf v) := fun v => (hTf v).locallyCompactSpace
  haveI := hdt.isMulRightInvariant hR
  obtain ⟨_, _, _, hμ⟩ := hμ
  obtain ⟨_, _, _, hdt⟩ := hdt
  obtain ⟨S, hS⟩ := exists_finset_of_eventually (h1.and (hμ.1.and hdt.1))
  have hc : ∀ v ∉ S, cf v = 1 := fun v hv => by
    have := (hasQuotInt_indicator_mul (dt := dtf v) (dh := μf v) (hTf v) (hX.isOpen_K v) (hX.isCompact_K v)).2
    rw [← (hf v).2, (hS v hv).1, this, Measure.real, Measure.real, (hS v hv).2.1, (hS v hv).2.2]
    simp
  refine ⟨eventually_of_finset S hc, ?_⟩
  choose fa a1 a2 a3 using fun w => (ha w).exists_lift (hTa w) (ia w)
  choose g b1 b2 b3 using fun v => (hf v).exists_lift (hTf v) (jf v)
  let ff : ∀ v, Yf v → ℂ := fun v => if v ∈ S then g v else (K v : Set (Yf v)).indicator 1
  have e1 : ∀ v ∈ S, ff v = g v := fun v hv => if_pos hv
  have e2 : ∀ v ∉ S, ff v = (K v : Set (Yf v)).indicator 1 := fun v hv => if_neg hv
  obtain ⟨hI, hI'⟩ := hμ.integral_tensor_indicator (fun w => (hX.continuous_pa w).measurable)
    (fun v => (hX.continuous_pf v).measurable) (fun v => (hX.isOpen_K v).measurableSet) hX.eventually_mem
    (fun v hv => (hS v hv).2.1) e2 a1 fun v hv => e1 v hv ▸ b1 v
  have hKT : ∀ v {y}, y ∈ K v → y ∈ (Tf v : Set (Yf v)) * (K v : Set (Yf v)) := fun v y hy =>
    ⟨1, one_mem _, y, hy, one_mul y⟩
  have key : ∀ x, (∀ v ∉ S, pf v x ∈ K v) →
      ∫ t : T, (∏ w, fa w (pa w (t * x))) * ∏ᶠ v, ff v (pf v (t * x)) ∂dt =
        (∏ w, φa w (pa w x)) * ∏ᶠ v, φf v (pf v x) := fun x hx => by
    have := (hdt.integral_tensor_indicator (fun w => (hR.continuous_pa w).measurable)
      (fun v => (hR.continuous_pf v).measurable) (fun v => (hR.isOpen_K v).measurableSet) hR.eventually_mem
      (fa := fun w t => fa w (t * pa w x)) (ff := fun v t => ff v (t * pf v x))
      (fun v hv => (hS v hv).2.2) (fun v hv => funext fun t => by
        rw [e2 v hv]; exact if_congr ((K v).mul_mem_cancel_right (hx v hv)) rfl rfl)
      (fun w => (a3 w _).1) fun v hv => by rw [e1 v hv]; exact (b3 v _).1).2
    simp only [ea, ef, ← map_mul] at this
    rw [this, finprod_eq_prod_of_mem (K := fun v => K v)
      (fun v hv y hy => by rw [(hS v hv).1, indicator_of_mem (hKT v hy), Pi.one_apply]) hx]
    exact congrArg₂ _ (Finset.prod_congr rfl fun w _ => (a3 w _).2)
      (Finset.prod_congr rfl fun v hv => by rw [e1 v hv]; exact (b3 v _).2)
  convert (weil_integral (dt := dt) hT hI).2 using 1
  · funext x
    by_cases hx : ∀ v ∉ S, pf v x ∈ (Tf v : Set (Yf v)) * (K v : Set (Yf v))
    · have : ∀ v, ∃ s : Tf v, (v ∉ S → s * pf v x ∈ K v) ∧ (pf v x ∈ K v → s = 1) := fun v => by
        by_cases h : pf v x ∈ K v
        · exact ⟨1, fun _ => by simpa using h, fun _ => rfl⟩
        · by_cases hv : v ∈ S
          · exact ⟨1, fun h' => absurd hv h', fun _ => rfl⟩
          · obtain ⟨s, hs, k, hk, e⟩ := hx v hv
            exact ⟨⟨s, hs⟩⁻¹, fun _ => by simpa [← e] using hk, fun h' => absurd h' h⟩
      choose s s1 s2 using this
      obtain ⟨u, -, hu⟩ := hR.exists_eq 1 s ((hX.eventually_mem x).mono fun v hv => s2 v hv ▸ one_mem _)
      refine Eq.trans ?_ ((key (u * x) fun v hv => by rw [map_mul, ← ef, hu]; exact s1 v hv).symm.trans
        (leftInv_integral (dt := dt) (fun x => (∏ w, fa w (pa w x)) * ∏ᶠ v, ff v (pf v x)) u u.2 x))
      simp only [map_mul, ← ea, ← ef, fun w => ia w _ (qa w u).2, fun v => jf v _ (qf v u).2]
    · rw [finprod_eq_zero_of_notMem (fun v hv => (hS v hv).1) ((hX.eventually_mem x).mono fun v => hKT v) hx, mul_zero]
      refine (integral_eq_zero_of_ae (.of_forall fun t => ?_)).symm
      refine mul_eq_zero_of_right _ (finprod_eq_zero_of_notMem e2 (hX.eventually_mem _) fun h => hx fun v hv => ?_)
      exact ⟨_, (qf v t⁻¹).2, _, h v hv, by simp [ef]⟩
  · rw [hI', finprod_eq_prod_of_mulSupport_subset (s := S) _ fun v hv => by_contra fun h => hv (hc v h)]
    exact congrArg₂ _ (Finset.prod_congr rfl fun w _ => (a2 w).symm)
      (Finset.prod_congr rfl fun v hv => by rw [e1 v hv, b2])
end GlobalTheory.Orb
