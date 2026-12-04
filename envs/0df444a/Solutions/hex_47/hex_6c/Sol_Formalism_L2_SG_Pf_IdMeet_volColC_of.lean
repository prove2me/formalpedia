-- Prove2me | solution 1 for Formalism.L2.SG.Pf.IdMeet.volColC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:24:30.190155+00:00
-- url     : https://prove2.me/submissions/8e62e1a4-06ca-4e1c-bdd3-c9abaa2ad396

import Definitions.hex_f0.hex_4a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdMeetVolSteps
import Definitions.hex_70.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_IdMeetVolColPf
import Theorems.hex_fb.hex_f7.Thm_Formalism_L2_SG_Pf_IdMeet_gcS_sub
import Theorems.hex_01.hex_7f.Thm_Formalism_L2_SG_Pf_IdMeet_isSFund_conjImg
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_75.hex_50.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_zero
import Theorems.hex_bd.hex_a5.Thm_Formalism_MainNotions_S_LargeEv_mono
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_39.hex_1c.Thm_Formalism_MainNotions_S_OwnEv_mono
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_8d.hex_d0.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_zero
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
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
attribute [local simp] Formalism.L2.Host.algC_coe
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.IdMeet
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped Classical ENNReal
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.PoincareInHH.Cut
namespace Formalism.L2.SG.Pf.IdMeet
theorem _root_.solution (h1 : NOinfEqC) (h2 : NOcolEqC) (h3 : GcCountC) (h4 : FundMeasEqC) (h5 : IndexVolC)
    (h6 : IndexTransferC) (h7 : ConjUC) (h8 : GcFundC) (h9 : GcConjC) (h10 : HinfConjC) : VolColC := by
  intro D X Y u ρ Ω hΩ
  let Γ : Hfin X u → Subgroup X.B.I.Ginf := fun h => GcS X u Y.hK ((h : X.B.I.Gf) * X.xu u)
  let U : Hfin X u → Subgroup X.B.I.Gf := fun h => UcS X u Y.hK ((h : X.B.I.Gf) * X.xu u)
  have hsub : ∀ h, ((Γ h : Subgroup X.B.I.Ginf) : Set X.B.I.Ginf) ⊆ X.NinfU u := fun h => gcS_sub X u Y.hK _
  have hcnt : ∀ h, Countable (Γ h) := fun h => h3 D X u Y.hK _
  let Ωh : Hfin X u → Set X.B.I.Ginf := fun h => Classical.choose (h8 D X Y u h)
  have hΩh : ∀ h, IsSFund X.B.I (Γ h) (Ωh h) := fun h => Classical.choose_spec (h8 D X Y u h)
  let F : Hfin X u → ℝ≥0∞ := fun h => X.muN u (Ωh h)
  have hF : ∀ h Ω', IsSFund X.B.I (Γ h) Ω' → X.muN u Ω' = F h := fun h Ω' hΩ' =>
    h4 D X u (Γ h) Ω' (Ωh h) (hsub h) (hcnt h) hΩ' (hΩh h)

  have hratio : ∀ g h : Hfin X u,
      F g * ((Γ h).relIndex (Γ g) : ℝ≥0∞) = F h * ((Γ g).relIndex (Γ h) : ℝ≥0∞) := by
    intro g h
    have hne1 : (Γ h ⊓ Γ g).relIndex (Γ g) ≠ 0 := by
      rw [Subgroup.inf_relIndex_right, (h6 D X u Y.hK g h).1]; exact (h6 D X u Y.hK g h).2
    have hne2 : (Γ g ⊓ Γ h).relIndex (Γ h) ≠ 0 := by
      rw [Subgroup.inf_relIndex_right, (h6 D X u Y.hK h g).1]; exact (h6 D X u Y.hK h g).2
    obtain ⟨Ω1, hΩ1, hμ1⟩ := h5 D X u (Γ g) (Γ h ⊓ Γ g) (Ωh g) inf_le_right (hsub g) (hcnt g) hne1 (hΩh g)
    obtain ⟨Ω2, hΩ2, hμ2⟩ := h5 D X u (Γ h) (Γ g ⊓ Γ h) (Ωh h) inf_le_right (hsub h) (hcnt h) hne2 (hΩh h)
    rw [inf_comm] at hΩ2
    have hc : Countable ↥(Γ h ⊓ Γ g) := by
      exact Set.countable_coe_iff.2 ((Set.countable_coe_iff.1 (hcnt g)).mono (fun x hx => (Subgroup.mem_inf.1 hx).2))
    have heq := h4 D X u (Γ h ⊓ Γ g) Ω1 Ω2 (fun x hx => hsub g (Subgroup.mem_inf.1 hx).2) hc hΩ1 hΩ2
    rw [hμ1, hμ2, Subgroup.inf_relIndex_right, Subgroup.inf_relIndex_right] at heq
    rw [mul_comm, heq, mul_comm]

  have hU : ∀ g h : Hfin X u, U (g * h) = (U h).map (MulAut.conj (g : X.B.I.Gf)).toMonoidHom := by
    intro g h
    have := h7 D X u Y.hK g ((h : X.B.I.Gf) * X.xu u)
    simp only [U, Subgroup.coe_mul, mul_assoc]
    exact this
  have hinj : ∀ g : Hfin X u, Function.Injective (MulAut.conj (g : X.B.I.Gf)).toMonoidHom :=
    fun g => (MulAut.conj (g : X.B.I.Gf)).injective
  have hidx : ∀ g h : Hfin X u, (U (g * h)).relIndex (U g) = (U h).relIndex (U 1) := by
    intro g h
    have e := hU g 1
    rw [mul_one] at e
    rw [hU g h, e, Subgroup.relIndex_map_map_of_injective _ _ (hinj g)]
  have hidx' : ∀ g h : Hfin X u, (U g).relIndex (U (g * h)) = (U 1).relIndex (U h) := by
    intro g h
    have e := hU g 1
    rw [mul_one] at e
    rw [hU g h, e, Subgroup.relIndex_map_map_of_injective _ _ (hinj g)]
  have hG : ∀ g h : Hfin X u, (Γ h).relIndex (Γ g) = (U h).relIndex (U g) := fun g h => (h6 D X u Y.hK g h).1
  have hGne : ∀ g h : Hfin X u, (Γ h).relIndex (Γ g) ≠ 0 := fun g h => by
    rw [hG]; exact (h6 D X u Y.hK g h).2

  have hmul : ∀ g h : Hfin X u, F (g * h) * F 1 = F g * F h := by
    intro g h
    have E1 := hratio g (g * h)
    have E2 := hratio 1 h
    set A : ℕ := (U h).relIndex (U 1) with hA
    set B : ℕ := (U 1).relIndex (U h) with hB
    have hA1 : (Γ (g * h)).relIndex (Γ g) = A := by
      rw [hG, hA, hidx g h]
    have hB1 : (Γ g).relIndex (Γ (g * h)) = B := by
      rw [hG, hB, hidx' g h]
    have hA2 : (Γ h).relIndex (Γ 1) = A := by rw [hG]
    have hB2 : (Γ 1).relIndex (Γ h) = B := by rw [hG]
    have hA0 : A ≠ 0 := by rw [← hA2]; exact hGne 1 h
    have hB0 : B ≠ 0 := by rw [← hB2]; exact hGne h 1
    rw [hA1, hB1] at E1
    rw [hA2, hB2] at E2
    have hAB0 : ((A : ℝ≥0∞) * B) ≠ 0 := mul_ne_zero (by exact_mod_cast hA0) (by exact_mod_cast hB0)
    have hABt : ((A : ℝ≥0∞) * B) ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top A) (ENNReal.natCast_ne_top B)
    refine (ENNReal.mul_left_inj hAB0 hABt).1 ?_
    calc F (g * h) * F 1 * (A * B) = (F (g * h) * B) * (F 1 * A) := by ring
      _ = (F g * A) * (F h * B) := by rw [← E1, E2]
      _ = F g * F h * (A * B) := by ring

  have hinv : ∀ (γ : Gam X u) (h : Hfin X u) (κ : Ku X u Y.hK), F (iotaF X u γ * h * (κ : Hfin X u)) = F h := by
    intro γ h κ
    set c : X.B.I.Ginf := (γ : X.B.I.GA).1 with hc
    have hcH : c ∈ Hinf X u := (Subgroup.mem_prod.1 (Subgroup.mem_inf.1 γ.2).2).1
    have hset := h9 D X u Y.hK γ h κ
    have hS : ∀ s, s ∈ ((Γ (iotaF X u γ * h * (κ : Hfin X u)) : Subgroup X.B.I.Ginf) : Set X.B.I.Ginf) ↔
        ∃ t ∈ ((Γ h : Subgroup X.B.I.Ginf) : Set X.B.I.Ginf), c * t * c⁻¹ = s := by
      intro s
      have := Set.ext_iff.1 hset s
      simpa [Γ] using this
    have hfund := isSFund_conjImg X _ _ (Ωh h) c hS (hΩh h)
    rw [← hF _ _ hfund]
    exact h10 D X u c hcH (Ωh h) (hΩh h).1

  have hfin : (Set.range F).Finite := by
    refine (Set.finite_range (fun ρ : (Y.cs u).Cl => F ((Y.cs u).h ρ))).subset ?_
    rintro _ ⟨h, rfl⟩
    obtain ⟨ρ, ⟨γ, κ, hh⟩, -⟩ := Y.colReps u h
    exact ⟨ρ, by rw [hh, hinv]⟩

  have hconst : ∀ h, F h = F 1 := by
    intro h
    have E := hratio 1 h
    have ha : (Γ h).relIndex (Γ 1) ≠ 0 := hGne 1 h
    have hb : (Γ 1).relIndex (Γ h) ≠ 0 := hGne h 1
    have ha' : ((Γ h).relIndex (Γ 1) : ℝ≥0∞) ≠ 0 := by exact_mod_cast ha
    have hb' : ((Γ 1).relIndex (Γ h) : ℝ≥0∞) ≠ 0 := by exact_mod_cast hb
    by_cases h0 : F 1 = 0
    · rw [h0, zero_mul] at E
      rcases mul_eq_zero.1 E.symm with e | e
      · rw [e, h0]
      · exact absurd e hb'
    by_cases ht : F 1 = ⊤
    · rw [ht, ENNReal.top_mul ha'] at E
      rcases ENNReal.mul_eq_top.1 E.symm with ⟨-, e⟩ | ⟨e, -⟩
      · exact absurd e (ENNReal.natCast_ne_top _)
      · rw [e, ht]

    have hpos : ∀ k, F k ≠ 0 ∧ F k ≠ ⊤ := by
      intro k
      have Ek := hratio 1 k
      have hak : ((Γ k).relIndex (Γ 1) : ℝ≥0∞) ≠ 0 := by exact_mod_cast hGne 1 k
      have hbk : ((Γ 1).relIndex (Γ k) : ℝ≥0∞) ≠ 0 := by exact_mod_cast hGne k 1
      constructor
      · intro e; rw [e, zero_mul] at Ek
        rcases mul_eq_zero.1 Ek with e' | e'
        · exact h0 e'
        · exact hak e'
      · intro e; rw [e, ENNReal.top_mul hbk] at Ek
        rcases ENNReal.mul_eq_top.1 Ek with ⟨-, e'⟩ | ⟨e', -⟩
        · exact ENNReal.natCast_ne_top _ e'
        · exact ht e'
    let q : Hfin X u → ℝ := fun k => (F k).toReal / (F 1).toReal
    have hF1 : 0 < (F 1).toReal := ENNReal.toReal_pos h0 ht
    have hq : ∀ g k, q (g * k) = q g * q k := by
      intro g k
      have := congrArg ENNReal.toReal (hmul g k)
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul] at this
      simp only [q]
      field_simp
      linarith [this]
    have hqpow : ∀ n : ℕ, q (h ^ n) = q h ^ n := by
      intro n
      induction n with
      | zero => simp [q, hF1.ne']
      | succ n ih => rw [pow_succ, hq, ih, pow_succ]
    have hqpos : 0 < q h := div_pos (ENNReal.toReal_pos (hpos h).1 (hpos h).2) hF1
    have hq1 : q h = 1 := by
      by_contra hne
      have hinjq : Function.Injective (fun n : ℕ => q h ^ n) := pow_right_injective₀ hqpos hne
      have hrange : (Set.range (fun n : ℕ => q h ^ n)).Finite := by
        refine ((hfin.image (fun x : ℝ≥0∞ => x.toReal / (F 1).toReal))).subset ?_
        rintro _ ⟨n, rfl⟩
        exact ⟨F (h ^ n), ⟨h ^ n, rfl⟩, by simp only [q] at hqpow; exact hqpow n⟩
      exact Set.infinite_range_of_injective hinjq hrange
    have : (F h).toReal = (F 1).toReal := by
      have := hq1; simp only [q] at this
      field_simp at this; linarith
    exact (ENNReal.toReal_eq_toReal_iff' (hpos h).2 ht).1 this

  have hρ : IsSFund X.B.I (Γ ((Y.cs u).h ρ)) Ω := by
    have := h2 D X Y u ρ
    rw [this] at hΩ
    exact hΩ
  have h1' : IsSFund X.B.I (Γ 1) (Y.FN u) := by
    have e := h1 D X u Y.hK
    have hFN := Y.FN_fund u
    rw [e] at hFN
    simpa [Γ] using hFN
  rw [hF _ _ hρ, hF _ _ h1', hconst]
end Formalism.L2.SG.Pf.IdMeet
