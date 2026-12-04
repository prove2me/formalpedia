-- Prove2me | solution 1 for GlobalTheory.Orb.FubiniQuot.quotInt_eq_zero_of_fiber
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T11:19:50.177553+00:00
-- url     : https://prove2.me/submissions/e8777f21-28a8-4169-9a51-75eeaf3fd497

import Mathlib
import Definitions.hex_66.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MeasurePreservingRmulQuotMeas
import Definitions.hex_92.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasOrbIntTensorOfHasOrbInt
import Definitions.hex_50.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QuotientMeasureFibration
import Theorems.hex_3b.hex_2e.Thm_GlobalTheory_Orb_FubiniQuot_quotInt_prod_eq_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_3c.hex_76.Thm_GlobalTheory_AdelicU_embOverOf_val
import Theorems.hex_de.hex_5c.Thm_GlobalTheory_AdelicU_heightGL_one
import Theorems.hex_f1.hex_3d.Thm_GlobalTheory_AdelicU_height_one
import Theorems.hex_6d.hex_40.Thm_GlobalTheory_AdelicU_infEmb_tmul
import Theorems.hex_b0.hex_b7.Thm_GlobalTheory_AdelicU_restrictedEquiv_apply
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d7.hex_9e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_InvariantRadonFibre_fibreIntegral_mk
import Theorems.hex_93.hex_37.Thm_GlobalTheory_LocalLattice_hermPairing_apply
import Theorems.hex_cf.hex_73.Thm_GlobalTheory_Orb_HasOrbInt_prod
import Theorems.hex_b7.hex_d2.Thm_GlobalTheory_Orb_hasQuotInt_map
import Theorems.hex_0d.hex_7f.Thm_GlobalTheory_Orb_quotMeas_smul_left
import Theorems.hex_0e.hex_d8.Thm_GlobalTheory_Orb_quotMeas_smul_right
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_7b.hex_f0.Thm_GlobalTheory_RestrMeas_normHaar_self
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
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
open MeasureTheory Set GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal NNReal
noncomputable section
open GlobalTheory GlobalTheory.Orb GlobalTheory.Orb.FubiniQuot
namespace GlobalTheory.Orb.FubiniQuot
theorem _root_.solution (A : Type) [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [SecondCountableTopology A] [LocallyCompactSpace A] [T2Space A] [MeasurableSpace A] [BorelSpace A] (B : Type)
    [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [SecondCountableTopology B] [LocallyCompactSpace B]
    [T2Space B] [MeasurableSpace B] [BorelSpace B] (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [SecondCountableTopology H] [LocallyCompactSpace H] [T2Space H] [MeasurableSpace H] [BorelSpace H]
    (e : A × B ≃ₜ* H) (TA : Subgroup A) (TB : Subgroup B) (T : Subgroup H)
    (hmem : ∀ a b, e (a, b) ∈ T ↔ a ∈ TA ∧ b ∈ TB) (hT : IsClosed (T : Set H)) (hcomm : IsMulCommutative T)
    (dh : Measure H) [dh.IsHaarMeasure] (dt : Measure T) [dt.IsHaarMeasure] (da : Measure A) [da.IsHaarMeasure]
    (ds : Measure TA) [ds.IsHaarMeasure] (φ : H → ℂ) (hi : LeftInv T φ)
    (hint : Integrable (descend T φ) (quotMeas T dt dh))
    (h0 : ∀ b, quotInt TA ds da (fun a => φ (e (a, b))) = 0) : quotInt T dt dh φ = 0 := by
  let U : Subgroup (A × B) := T.comap (e : A × B →* H)
  have hU : ∀ x, x ∈ U ↔ x.1 ∈ TA ∧ x.2 ∈ TB := fun x => hmem x.1 x.2
  have h' : ∀ x, e x ∈ T ↔ x ∈ U := fun x => Iff.rfl
  have hA : IsClosed (TA : Set A) := by
    have : (TA : Set A) = (fun a => e (a, 1)) ⁻¹' (T : Set H) := Set.ext fun a => by simp [hmem]
    rw [this]
    exact hT.preimage (by fun_prop)
  have hB : IsClosed (TB : Set B) := by
    have : (TB : Set B) = (fun b => e (1, b)) ⁻¹' (T : Set H) := Set.ext fun b => by simp [hmem]
    rw [this]
    exact hT.preimage (by fun_prop)
  have hUc : IsClosed (U : Set (A × B)) := hT.preimage e.continuous
  haveI : LocallyCompactSpace TA := hA.locallyCompactSpace
  haveI : LocallyCompactSpace TB := hB.locallyCompactSpace
  haveI : LocallyCompactSpace T := hT.locallyCompactSpace
  have hc : ∀ x y : T, x * y = y * x := fun x y => hcomm.is_comm.comm x y
  have hcA : ∀ s s' : TA, s * s' = s' * s := fun s s' => by
    have := congrArg Subtype.val (hc ⟨e ((s : A), 1), (hmem _ _).2 ⟨s.2, TB.one_mem⟩⟩
      ⟨e ((s' : A), 1), (hmem _ _).2 ⟨s'.2, TB.one_mem⟩⟩)
    simp only [Subgroup.coe_mul, ← map_mul, Prod.mk_mul_mk, mul_one] at this
    exact Subtype.ext (congrArg Prod.fst (e.injective this))
  have hcB : ∀ s s' : TB, s * s' = s' * s := fun s s' => by
    have := congrArg Subtype.val (hc ⟨e (1, (s : B)), (hmem _ _).2 ⟨TA.one_mem, s.2⟩⟩
      ⟨e (1, (s' : B)), (hmem _ _).2 ⟨TA.one_mem, s'.2⟩⟩)
    simp only [Subgroup.coe_mul, ← map_mul, Prod.mk_mul_mk, mul_one] at this
    exact Subtype.ext (congrArg Prod.snd (e.injective this))
  haveI : ds.IsMulRightInvariant := ⟨fun g => by
    rw [show (fun x : TA => x * g) = (fun x => g * x) from funext fun x => hcA x g]
    exact map_mul_left_eq_self ds g⟩
  let dr : Measure TB := Measure.haar
  haveI : dr.IsMulRightInvariant := ⟨fun g => by
    rw [show (fun x : TB => x * g) = (fun x => g * x) from funext fun x => hcB x g]
    exact map_mul_left_eq_self dr g⟩
  haveI : dt.IsMulRightInvariant := ⟨fun g => by
    rw [show (fun x : T => x * g) = (fun x => g * x) from funext fun x => hc x g]
    exact map_mul_left_eq_self dt g⟩
  let dtU : Measure U := (ds.prod dr).map (prodSub hU)
  haveI : dtU.IsHaarMeasure := ContinuousMulEquiv.isHaarMeasure_map _ _
  haveI : dtU.IsMulRightInvariant := isMulRightInvariant_map (prodSub hU) _
  let dt' : Measure T := dtU.map (subEquiv e h')
  haveI : dt'.IsHaarMeasure := ContinuousMulEquiv.isHaarMeasure_map _ _
  haveI : dt'.IsMulRightInvariant := isMulRightInvariant_map (subEquiv e h') _

  let db : Measure B := Measure.haar
  let dh' : Measure H := (da.prod db).map e
  haveI : dh'.IsHaarMeasure := ContinuousMulEquiv.isHaarMeasure_map _ _
  have hiU : LeftInv U (φ ∘ e) := fun γ hγ g => by
    simp only [Function.comp, map_mul]
    exact hi _ hγ _
  have ht := hasQuotInt_map (e := e) (h := h') (hT := hUc) (dt := dtU) (dh := da.prod db) hi
    (quotInt T dt' dh' φ)
  have hk : Measure.haarScalarFactor dt dt' ≠ 0 := fun h => NeZero.ne dt (by
    rw [Measure.isMulLeftInvariant_eq_smul dt dt', h, zero_smul])
  have hc0 : Measure.haarScalarFactor dh dh' ≠ 0 := fun h => NeZero.ne dh (by
    rw [Measure.isMulLeftInvariant_eq_smul dh dh', h, zero_smul])
  obtain ⟨k, hk0, edt⟩ : ∃ k : ℝ≥0, k ≠ 0 ∧ dt = k • dt' := ⟨_, hk, Measure.isMulLeftInvariant_eq_smul dt dt'⟩
  obtain ⟨c, hc1, edh⟩ : ∃ c : ℝ≥0, c ≠ 0 ∧ dh = c • dh' := ⟨_, hc0, Measure.isMulLeftInvariant_eq_smul dh dh'⟩
  subst edt edh
  have e1 : quotMeas T (k • dt') (c • dh') = ((k⁻¹ * c : ℝ≥0) : ℝ≥0∞) • quotMeas T dt' dh' := by
    rw [quotMeas_smul_right hT hk0, show c • dh' = (c : ℝ≥0∞) • dh' from rfl, quotMeas_smul_left hT,
      show ∀ (r : ℝ≥0) (μ : Measure (Quot T)), r • μ = (r : ℝ≥0∞) • μ from fun _ _ => rfl, smul_smul,
      ENNReal.coe_mul]
  have hr0 : ((k⁻¹ * c : ℝ≥0) : ℝ≥0∞) ≠ 0 := by simp [hk0, hc1]
  rw [e1] at hint
  have hint' := (integrable_smul_measure hr0 ENNReal.coe_ne_top).1 hint
  have hI := (ht.1.1 ⟨hint', rfl⟩).1
  have h00 := quotInt_prod_eq_zero hU hA hB da db ds dr (φ ∘ e) hiU hI h0
  have hz : quotInt T dt' dh' φ = 0 := ht.2.trans h00
  rw [quotInt, e1, integral_smul_measure]
  rw [quotInt] at hz
  rw [hz, smul_zero]
end GlobalTheory.Orb.FubiniQuot
