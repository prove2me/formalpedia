-- Prove2me | solution 1 for GlobalTheory.FlagMeas.measurable_deg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T01:20:38.613391+00:00
-- url     : https://prove2.me/submissions/c2bb2eea-bb23-40af-a9fa-4ca008c7ef80

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_1f.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableSetHasFlag
import Theorems.hex_c7.hex_5b.Thm_GlobalTheory_FlagMeas_totCx
import Theorems.hex_bd.hex_f5.Thm_GlobalTheory_FlagMeas_frm_unit
import Theorems.hex_bc.hex_f4.Thm_GlobalTheory_FlagMeas_continuous_frm_inv
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_1e.hex_17.Thm_Formalism_HN_htGram
import Theorems.hex_c3.hex_98.Thm_Formalism_HN_plLat
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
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
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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


section
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
namespace GlobalTheory.FlagMeas
private theorem continuous_fcoord_frm (I : AutInst) (w : InfinitePlace I.E) (y : Fin I.n → I.E) (i : Fin I.n) :
    Continuous fun g : I.Ginf => Formalism.HermitianLatticesTheory.fcoord (bas I) (frm I (g, 1)) w y i := by
  show Continuous fun g : I.Ginf => ((frm I (g, 1) w)⁻¹ *ᵥ Formalism.HermitianLatticesTheory.vecAt (bas I) w y) i
  exact (continuous_apply i).comp ((continuous_frm_inv I w).matrix_mulVec continuous_const)
private theorem exists_linearIndependent_span_le_rkK_eq (I : AutInst) (N : Submodule (𝓞 I.E) (Fin I.n → I.E)) :
    ∃ (j : ℕ) (e : Fin j → Fin I.n → I.E), LinearIndependent I.E e ∧
      Submodule.span (𝓞 I.E) (Set.range e) ≤ N ∧ rkK N = j := by
  obtain ⟨b, hbN, hspan, hli⟩ := exists_linearIndependent I.E (N : Set (Fin I.n → I.E))
  have : Finite b := hli.finite_of_isNoetherian
  haveI : Fintype b := Fintype.ofFinite b
  have hli' : LinearIndependent I.E fun i : Fin (Fintype.card b) =>
      ((Fintype.equivFin b).symm i : Fin I.n → I.E) :=
    hli.comp _ (Fintype.equivFin b).symm.injective
  have hre : Set.range (fun i : Fin (Fintype.card b) => ((Fintype.equivFin b).symm i : Fin I.n → I.E)) = b := by
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      exact ((Fintype.equivFin b).symm i).2
    · intro hv
      exact ⟨Fintype.equivFin b ⟨v, hv⟩, by simp⟩
  refine ⟨Fintype.card b, _, hli', ?_, ?_⟩
  · rw [Submodule.span_le, hre]
    exact hbN
  · show Module.finrank I.E (Submodule.span I.E (N : Set (Fin I.n → I.E))) = _
    have hc := finrank_span_eq_card hli'
    rw [hre] at hc
    rw [← hspan, hc, Fintype.card_fin]
end GlobalTheory.FlagMeas
end
end

set_option autoImplicit false
open GlobalTheory.Count Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField MeasureTheory Finset
noncomputable section
open GlobalTheory GlobalTheory.FlagMeas
namespace GlobalTheory.FlagMeas
theorem _root_.solution (I : AutInst) (N : Submodule (𝓞 I.E) (Fin I.n → I.E)) (hN : N.FG) :
    Measurable fun x : I.GA => deg (rho I x) N := by
  have := totCx I
  obtain ⟨j, e, he, hle, hrk⟩ := exists_linearIndependent_span_le_rkK_eq I N
  set idx : ℝ := ((Submodule.span (𝓞 I.E) (Set.range e)).toAddSubgroup.relIndex N.toAddSubgroup : ℝ) with hidx_def
  set C1 : ℝ := (2 : ℝ) ^ (nPl I.E * rkK N) * |(NumberField.discr I.E : ℝ)| ^ (-(rkK N : ℝ) / 2) with hC1_def
  have hC1 : 0 < C1 := mul_pos (pow_pos two_pos _)
    (Real.rpow_pos_of_pos (abs_pos.2 (by exact_mod_cast NumberField.discr_ne_zero I.E)) _)
  have key : ∀ x : I.GA, deg (rho I x) N =
      -Real.log ((∏ v, (gramPl (bas I) (frm I x) v e).det.re) / idx / C1) := by
    intro x
    obtain ⟨h1, h2⟩ := Formalism.HN.htGram I.E (Fin I.n → I.E) (Fin I.n) (bas I) (frm I x) (frm_unit I x) j e he
    have h3 : ht (bas I) (frm I x) N * idx = ht (bas I) (frm I x) (Submodule.span (𝓞 I.E) (Set.range e)) :=
      h2 N hN hle hrk
    have hpos := (Formalism.HN.plLat I.E (Fin I.n → I.E) (Fin I.n) (bas I) (frm I x) (frm_unit I x)
      (Submodule.span (𝓞 I.E) (Set.range e)) (Submodule.fg_span (Set.finite_range e))).2.2
    have hidx : idx ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h3
      linarith
    have hht : ht (bas I) (frm I x) N = C1 * Formalism.F.covol (zl (rho I x) N) := rfl
    have hcov : Formalism.F.covol (zl (rho I x) N) = (∏ v, (gramPl (bas I) (frm I x) v e).det.re) / idx / C1 := by
      rw [← h1, ← h3, hht, mul_div_cancel_right₀ _ hidx, mul_div_cancel_left₀ _ hC1.ne']
    show -Real.log (Formalism.F.covol (zl (rho I x) N)) = _
    rw [hcov]
  have hH : Continuous fun g : I.Ginf => ∏ v, (gramPl (bas I) (frm I (g, 1)) v e).det.re := by
    refine continuous_finsetProd _ fun v _ => Complex.continuous_re.comp (Continuous.matrix_det ?_)
    refine continuous_matrix fun a c => ?_
    show Continuous fun g : I.Ginf => Formalism.HermitianLatticesTheory.majAt (bas I) (frm I (g, 1)) v (e a) (e c)
    unfold Formalism.HermitianLatticesTheory.majAt
    exact continuous_finsetSum _ fun i _ =>
      (continuous_star.comp (continuous_fcoord_frm I v (e a) i)).mul (continuous_fcoord_frm I v (e c) i)
  have hm : Measurable fun x : I.GA => ∏ v, (gramPl (bas I) (frm I x) v e).det.re :=
    hH.measurable.comp measurable_fst
  rw [show (fun x : I.GA => deg (rho I x) N) = fun x =>
      -Real.log ((∏ v, (gramPl (bas I) (frm I x) v e).det.re) / idx / C1) from funext key]
  exact ((hm.div_const _).div_const _).log.neg
end GlobalTheory.FlagMeas
