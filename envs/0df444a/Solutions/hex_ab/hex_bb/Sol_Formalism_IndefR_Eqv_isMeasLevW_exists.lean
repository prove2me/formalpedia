-- Prove2me | solution 1 for Formalism.IndefR.Eqv.isMeasLevW_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T19:05:42.998162+00:00
-- url     : https://prove2.me/submissions/df83b31f-d808-4225-9ab8-450f117ee398

import Definitions.hex_1a.hex_d4.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MeasFr
import Definitions.hex_36.hex_24.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_MeasLev
import Theorems.hex_52.hex_47.Thm_Formalism_IndefR_Eqv_cond_change
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_2d.hex_6a.Thm_Formalism_IndefR_Eqv_MF_cond_iff
import Theorems.hex_2a.hex_cc.Thm_Formalism_IndefR_Eqv_MF_frA_nonempty
import Theorems.hex_75.hex_46.Thm_Formalism_IndefR_Eqv_MF_frame_change
import Theorems.hex_13.hex_54.Thm_Formalism_IndefR_Eqv_MF_gramAt_herm
import Theorems.hex_8c.hex_91.Thm_Formalism_IndefR_Eqv_MU_map_conj_upq
import Theorems.hex_1f.hex_e2.Thm_Formalism_IndefR_Eqv_eq_thetaC
import Theorems.hex_96.hex_22.Thm_Formalism_IndefR_Eqv_finE_brg
import Theorems.hex_e6.hex_25.Thm_Formalism_IndefR_Eqv_ga_facts
import Theorems.hex_21.hex_82.Thm_Formalism_IndefR_Eqv_gf_facts
import Theorems.hex_cb.hex_50.Thm_Formalism_IndefR_Eqv_isInfFam_thetaC
import Theorems.hex_3a.hex_76.Thm_Formalism_IndefR_Eqv_kf_isCompact_isOpen_of_levelA
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_01.hex_67.Thm_Formalism_MainNotions_BridgeLemma_LocGen_mul
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_85.hex_2e.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InA_mul
import Theorems.hex_ba.hex_75.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_smul
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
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
import Theorems.hex_1c.hex_61.Thm_UpperTheory_MU_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.blk_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_revF
attribute [local simp] Formalism.DoubleCosetMeasures.P.Phase.revF_val
attribute [local simp] Formalism.FourierDecayAlt.P.A5x5.mv_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_cast
attribute [local simp] Formalism.SL.P.SphereChartDerivatives.sn_last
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
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D}
local notation "ρv" v => (Equiv.symm (Formalism.L2.Host.tauPl D)) v
namespace Formalism.IndefR.Eqv
theorem _root_.solution
    (good : ∀ ρ : D.what₂.Tau, Measure (UpqT (V.sig (tauE D ρ)).1 (V.sig (tauE D ρ)).2) → Prop)
    (hgH : ∀ ρ m, good ρ m → m.IsHaarMeasure) (hex : ∀ ρ, ∃ m, good ρ m)
    (huq : ∀ ρ m m', good ρ m → good ρ m' → m' = m) (hS : V.SigOK)
    (K : Subgroup (GL (Fin V.rank) (Lev.EAf D))) (hK : IsLevelA V K) : ∃ μ, Lev.IsMeasLevW V K good μ := by
  obtain ⟨F⟩ := MF.frA_nonempty hS
  choose m0 hm0 using hex
  haveI : ∀ ρ, (m0 ρ).IsHaarMeasure := fun ρ => hgH ρ _ (hm0 ρ)
  obtain ⟨g1, g2, g3⟩ := gf_facts (MF.toFrames F)
  obtain ⟨h1, h2, h3, h4, h5⟩ := ga_facts D V
  obtain ⟨hkc, hko⟩ := kf_isCompact_isOpen_of_levelA (MF.toFrames F) K hK
  set νf : Measure (UI.instV (MF.toFrames F)).Gf := Measure.haar
  have hk0 : νf (kf (MF.toFrames F) K) ≠ 0 := (hko.measure_pos νf ⟨1, K.one_mem⟩).ne'
  have hkt : νf (kf (MF.toFrames F) K) ≠ ⊤ := hkc.measure_lt_top.ne
  set μf := (νf (kf (MF.toFrames F) K))⁻¹ • νf
  haveI hμf : μf.IsHaarMeasure := by
    exact Measure.IsHaarMeasure.smul _ (ENNReal.inv_ne_zero.mpr hkt) (ENNReal.inv_ne_top.mpr hk0)
  haveI hmv : ∀ v, ((m0 (ρv v)).map (MF.phiR F v)).IsHaarMeasure := fun v =>
    (MF.phiR F v).toMulEquiv.isHaarMeasure_map (m0 (ρv v)) (MF.phiR F v).continuous (MF.phiR F v).symm.continuous
  set μi := Measure.pi fun v => (m0 (ρv v)).map (MF.phiR F v)
  have hμi : μi.IsHaarMeasure := Measure.pi.isHaarMeasure _
  have hsi : SFinite μi := inferInstance
  have hsf : SFinite μf := inferInstance
  have hmm : MeasurableMul (UI.instV (MF.toFrames F)).Gf := inferInstance
  have hmi : MeasurableMul ((v : InfinitePlace D.host.F) → Formalism.REAL.UJ ((MF.toFrames F).ε v)) := inferInstance
  have hprod : (μi.prod μf).IsHaarMeasure := Measure.prod.instIsHaarMeasure μi μf
  let μA : Measure (UI.instV (MF.toFrames F)).GA := μi.prod μf
  haveI hμA : μA.IsHaarMeasure := hprod
  refine ⟨μA.map (UI.brg (MF.toFrames F)), ?_, ?_⟩
  · exact (UI.brg (MF.toFrames F)).toMulEquiv.isHaarMeasure_map μA (UI.brg (MF.toFrames F)).continuous
      (UI.brg (MF.toFrames F)).symm.continuous
  refine ⟨⟨thetaC D, isInfFam_thetaC D⟩, fun θ hθ => ?_⟩
  rw [eq_thetaC D hθ]
  refine ⟨⟨F.A, F.hA⟩, fun A hA => ?_⟩
  refine ⟨⟨m0, hm0⟩, fun m hm => ?_⟩
  have hmm : m = m0 := funext fun ρ => huq ρ _ _ (hm0 ρ) (hm ρ)
  subst hmm
  intro B hB
  choose u hu using fun ρ => MF.frame_change (F.e ρ) (gramAt D V ρ) (isUnit_iff_ne_zero.mpr (MF.gramAt_det ρ))
    (MF.gramAt_herm ρ) (F.A ρ) (A ρ) (F.hA ρ) (hA ρ)
  set B' := fun ρ => (fun c => u ρ * c * (u ρ)⁻¹) ⁻¹' B ρ
  have hB' : ∀ ρ, m ρ (B' ρ) = m ρ (B ρ) := by
    intro ρ
    have hc : Continuous (fun c => u ρ * c * (u ρ)⁻¹) := (continuous_const.mul continuous_id).mul continuous_const
    show m ρ ((fun c => u ρ * c * (u ρ)⁻¹) ⁻¹' B ρ) = _
    rw [← Measure.map_apply hc.measurable (hB ρ)]
    have := MU.map_conj_upq (m ρ) (u ρ)⁻¹
    simp only [inv_inv] at this
    rw [this]
  have hset : {h : GA D V | Lev.finE V h ∈ K ∧ ∀ ρ, ∃ b ∈ B ρ,
      UpqT.mat b * A ρ = A ρ * infMat D.sp.cm.sig V.gram (thetaC D ρ) h} =
      {h : GA D V | Lev.finE V h ∈ K ∧ ∀ ρ, ∃ c ∈ B' ρ,
      UpqT.mat c * F.A ρ = F.A ρ * infMat D.sp.cm.sig V.gram (thetaC D ρ) h} := by
    ext h
    simp only [Set.mem_setOf_eq]
    refine and_congr Iff.rfl (forall_congr' fun ρ => ?_)
    exact cond_change (F.A ρ) (A ρ) (u ρ) (hu ρ) (B ρ) _
  rw [hset, ← Finset.prod_congr rfl fun ρ _ => hB' ρ]
  have hpre : (UI.brg (MF.toFrames F)) ⁻¹' {h : GA D V | Lev.finE V h ∈ K ∧ ∀ ρ, ∃ c ∈ B' ρ,
      UpqT.mat c * F.A ρ = F.A ρ * infMat D.sp.cm.sig V.gram (thetaC D ρ) h} =
      (Set.univ.pi fun v => MF.phiR F v '' B' (ρv v)) ×ˢ kf (MF.toFrames F) K := by
    ext x
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_prod, Set.mem_univ_pi]
    rw [finE_brg, and_comm]
    refine and_congr ?_ Iff.rfl
    constructor
    · intro h v _
      exact (MF.cond_iff F x v (B' (ρv v))).mp (h (ρv v))
    · intro h ρ
      have := (MF.cond_iff F x (Formalism.L2.Host.tauPl D ρ) (B' (ρv (Formalism.L2.Host.tauPl D ρ)))).mpr
        (h (Formalism.L2.Host.tauPl D ρ) (Set.mem_univ _))
      rw [Equiv.symm_apply_apply] at this
      exact this
  have hmap := (UI.brg (MF.toFrames F)).toHomeomorph.toMeasurableEquiv.map_apply
    (μ := μi.prod μf) {h : GA D V | Lev.finE V h ∈ K ∧ ∀ ρ, ∃ c ∈ B' ρ,
      UpqT.mat c * F.A ρ = F.A ρ * infMat D.sp.cm.sig V.gram (thetaC D ρ) h}
  refine Eq.trans hmap ?_
  refine Eq.trans (congrArg (μi.prod μf) hpre) ?_
  rw [Measure.prod_prod, Measure.pi_pi]
  have hf1 : μf (kf (MF.toFrames F) K) = 1 := by
    show ((νf (kf (MF.toFrames F) K))⁻¹ • νf) (kf (MF.toFrames F) K) = 1
    rw [Measure.smul_apply, smul_eq_mul, ENNReal.inv_mul_cancel hk0 hkt]
  rw [hf1, mul_one]
  have hv : ∀ v, ((m (ρv v)).map (MF.phiR F v)) (MF.phiR F v '' B' (ρv v)) = m (ρv v) (B' (ρv v)) := by
    intro v
    rw [show ((m (ρv v)).map (MF.phiR F v)) = (m (ρv v)).map (MF.phiR F v).toHomeomorph.toMeasurableEquiv from rfl,
      MeasurableEquiv.map_apply]
    congr 1
    exact Set.preimage_image_eq _ (MF.phiR F v).injective
  simp only [hv]
  exact Fintype.prod_equiv (Equiv.symm (Formalism.L2.Host.tauPl D)) _ _ fun v => rfl
end Formalism.IndefR.Eqv
