-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RegroupPf.orbitUnfold_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T13:13:58.850613+00:00
-- url     : https://prove2.me/submissions/65eb529e-60f3-438f-9477-f481e929477b

import Definitions.hex_f4.hex_8b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_DoubleCosetSingleUnfolding
import Definitions.hex_61.hex_0d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPfUnfold
import Definitions.hex_ba.hex_5d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_RegroupPf
import Theorems.hex_a2.hex_ba.Thm_Formalism_L2_SG_Pf_RegroupPf_rel_out
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_20.hex_65.Thm_Formalism_L2_SG_Pf_RegroupPf_orbit_unfold
import Theorems.hex_06.hex_d2.Thm_Formalism_L2_SG_PoincareInHH_Cut_ph_right_K
import Theorems.hex_ab.hex_26.Thm_Formalism_L2_SG_TermOp_ratLink_mem
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_01.hex_67.Thm_Formalism_MainNotions_BridgeLemma_LocGen_mul
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_85.hex_2e.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InA_mul
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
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
open scoped Classical ComplexConjugate ENNReal NNReal
open MeasureTheory
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RegroupPf
open Formalism.L2.SG.FoldBound Formalism.L2.SG.PoincareSeriesSquareIntegrable NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.TermOp.KExpCut
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} {u u' : D.what₂.Word}
  {F0 : FlagG (VS D) D.R.rS ((Tu D u : ℕ) : D.host.E)} {F0' : FlagG (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E)}
  {what₂ rows' : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
  (cs : ColSys X u what₂) (cs' : ColSys X u' rows')
namespace Formalism.L2.SG.Pf.RegroupPf
theorem _root_.solution (hK : X.LevelSubgroupCharacter) (hWD : PhWellDef X u hK) (hWD' : PhWellDef X u' hK)
    (hFE : FundExists X u u' F0 F0' what₂ rows')
    (hinv : ∀ (T : Cu X u hK), ∀ s ∈ Srat X u, ∀ y, Ph X u hK T (s * y) = Ph X u hK T y)
    (hinv' : ∀ (T' : Cu X u' hK), ∀ s ∈ Srat X u', ∀ y, Ph X u' hK T' (s * y) = Ph X u' hK T' y)
    (hm : ∀ (T : Cu X u hK), Measurable (Ph X u hK T)) (hm' : ∀ (T' : Cu X u' hK), Measurable (Ph X u' hK T'))
    (hOA : OrbitAlg F0 F0' cs cs') : OrbitUnfold F0 F0' cs cs' hK := by
  intro Ωs hΩ T T' ρ ρ' hbound
  obtain ⟨N, lift, hNset, hNc, hCc, hl1, hlone, hlmul, hlS, hlK, hcov, huniq, hstab⟩ := hOA ρ ρ'
  set a := aC cs ρ with ha
  have hmemG : ∀ (n : N) (γ : GamCol cs cs' ρ ρ'), lift n * (γ : X.B.I.GA) ∈ GamCol cs cs' ρ ρ' := by
    intro n γ
    refine ⟨(Formalism.MainNotions.LeviCoordinates.rr_GF X.B.I).mul_mem (Subgroup.mem_inf.1 (hlS n)).1 γ.2.1, ?_⟩
    have e : kOf X u u' (cs.h ρ : X.B.I.Gf) (cs'.h ρ' : X.B.I.Gf) (lift n * (γ : X.B.I.GA)) =
        (a⁻¹ * (lift n).2 * a) * kOf X u u' (cs.h ρ : X.B.I.Gf) (cs'.h ρ' : X.B.I.Gf) (γ : X.B.I.GA) := by
      simp only [kOf, Prod.snd_mul, ha, aC]; group
    rw [e]
    exact hK.2.1 _ (hlK n) _ γ.2.2
  let act : N → ColCl cs cs' ρ ρ' → ColCl cs cs' ρ ρ' := fun n c =>
    Quotient.mk _ ⟨lift n * ColCl.pt cs cs' c, hmemG n (Quotient.out c)⟩
  have hact_pt : ∀ n c, (lift n * ColCl.pt cs cs' c)⁻¹ * ColCl.pt cs cs' (act n c) ∈ Srat X u' :=
    fun n c => rel_out cs cs' ⟨lift n * ColCl.pt cs cs' c, hmemG n (Quotient.out c)⟩
  have h1 : ∀ c, act 1 c = c := by
    intro c
    conv_rhs => rw [← Quotient.out_eq c]
    apply Quotient.sound
    show (lift 1 * ColCl.pt cs cs' c)⁻¹ * ColCl.pt cs cs' c ∈ Srat X u'
    rw [hlone, one_mul, inv_mul_cancel]
    exact (Srat X u').one_mem
  have hmul : ∀ n m c, act (n * m) c = act n (act m c) := by
    intro n m c
    apply Quotient.sound
    show (lift (n * m) * ColCl.pt cs cs' c)⁻¹ * (lift n * ColCl.pt cs cs' (act m c)) ∈ Srat X u'
    have e : (lift (n * m) * ColCl.pt cs cs' c)⁻¹ * (lift n * ColCl.pt cs cs' (act m c)) =
        (lift m * ColCl.pt cs cs' c)⁻¹ * ColCl.pt cs cs' (act m c) := by
      rw [hlmul]; group
    rw [e]
    exact hact_pt m c
  let F : ColCl cs cs' ρ ρ' → X.B.I.Ginf → ℂ := fun c y =>
    conj (Ph X u hK T (y, a)) * Ph X u' hK T' ((ColCl.pt cs cs' c)⁻¹ * (y, a))
  have hFm : ∀ c, Measurable (F c) := by
    intro c
    refine (Complex.continuous_conj.measurable.comp ((hm T).comp measurable_prodMk_right)).mul ?_
    exact (hm' T').comp ((measurable_const_mul _).comp measurable_prodMk_right)
  have hPh'rel : ∀ (γ δ : X.B.I.GA), γ⁻¹ * δ ∈ Srat X u' → ∀ x,
      Ph X u' hK T' (δ⁻¹ * x) = Ph X u' hK T' (γ⁻¹ * x) := by
    intro γ δ h x
    have e : δ⁻¹ * x = (γ⁻¹ * δ)⁻¹ * (γ⁻¹ * x) := by group
    rw [e, hinv' T' _ ((Srat X u').inv_mem h)]
  have hFeq : ∀ (n : N) c y, F (act n c) y = F c ((n : X.B.I.Ginf)⁻¹ * y) := by
    intro n c y
    set κ := a⁻¹ * (lift n).2 * a with hκ
    have hκK : κ ∈ X.K2 := hlK n
    have e1 : (((n : X.B.I.Ginf)⁻¹ * y, a) : X.B.I.GA) = (lift n)⁻¹ * (y, a) * (1, κ) := by
      refine Prod.ext ?_ ?_
      · simp [hl1 n]
      · simp only [Prod.snd_mul, Prod.snd_inv, hκ]; group
    have hn : conj (X.chi2 κ) * X.chi2 κ = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hK.2.2.2.2 κ hκK]; simp
    simp only [F]
    rw [e1, ph_right_K X u hK hWD T _ κ hκK, hinv T _ ((Srat X u).inv_mem (hlS n)),
      show (ColCl.pt cs cs' c)⁻¹ * ((lift n)⁻¹ * (y, a) * (1, κ)) =
        ((ColCl.pt cs cs' c)⁻¹ * (lift n)⁻¹ * (y, a)) * (1, κ) by group,
      ph_right_K X u' hK hWD' T' _ κ hκK,
      hPh'rel (lift n * ColCl.pt cs cs' c) (ColCl.pt cs cs' (act n c)) (hact_pt n c), map_mul]
    have e2 : (lift n * ColCl.pt cs cs' c)⁻¹ * ((y, a) : X.B.I.GA) =
        (ColCl.pt cs cs' c)⁻¹ * (lift n)⁻¹ * (y, a) := by group
    rw [e2]
    linear_combination (-(conj (Ph X u hK T (y, a)) * Ph X u' hK T' ((ColCl.pt cs cs' c)⁻¹ * (lift n)⁻¹ * (y, a)))) * hn

  let J := {t : GTerm X u u' F0 F0' what₂ rows' // TermOn cs cs' t ρ ρ'}
  have hptG : ∀ t : J, t.1.pt ∈ GamCol cs cs' ρ ρ' :=
    fun t => ⟨ratLink_mem X t.1.rep.2.1, t.2.2.2⟩
  let r : J → ColCl cs cs' ρ ρ' := fun t => Quotient.mk _ ⟨t.1.pt, hptG t⟩
  have hr : ∀ t : J, (t.1.pt)⁻¹ * ColCl.pt cs cs' (r t) ∈ Srat X u' := fun t => rel_out cs cs' ⟨t.1.pt, hptG t⟩
  have hcov' : ∀ c, ∃ j n, act n (r j) = c := by
    intro c
    obtain ⟨t, ht, n, hn⟩ := hcov c
    refine ⟨⟨t, ht⟩, n, ?_⟩
    conv_rhs => rw [← Quotient.out_eq c]
    apply Quotient.sound
    show (lift n * ColCl.pt cs cs' (r ⟨t, ht⟩))⁻¹ * ColCl.pt cs cs' c ∈ Srat X u'
    have e : (lift n * ColCl.pt cs cs' (r ⟨t, ht⟩))⁻¹ * ColCl.pt cs cs' c =
        ((t.pt)⁻¹ * ColCl.pt cs cs' (r ⟨t, ht⟩))⁻¹ * ((lift n * t.pt)⁻¹ * ColCl.pt cs cs' c) := by group
    rw [e]
    exact (Srat X u').mul_mem ((Srat X u').inv_mem (hr ⟨t, ht⟩)) hn
  have hrel_act : ∀ (n : N) (j j' : J), act n (r j) = r j' → (lift n * j.1.pt)⁻¹ * j'.1.pt ∈ Srat X u' := by
    intro n j j' h
    have h2 : (colRel cs cs' ρ ρ') ⟨lift n * ColCl.pt cs cs' (r j), hmemG n (Quotient.out (r j))⟩
        (Quotient.out (r j')) := by
      have := Quotient.exact (h.trans (Quotient.out_eq (r j')).symm)
      exact this
    have h3 : (lift n * ColCl.pt cs cs' (r j))⁻¹ * ColCl.pt cs cs' (r j') ∈ Srat X u' := h2
    have e : (lift n * j.1.pt)⁻¹ * j'.1.pt =
        ((j.1.pt)⁻¹ * ColCl.pt cs cs' (r j)) * ((lift n * ColCl.pt cs cs' (r j))⁻¹ * ColCl.pt cs cs' (r j')) *
          ((j'.1.pt)⁻¹ * ColCl.pt cs cs' (r j'))⁻¹ := by group
    rw [e]
    exact (Srat X u').mul_mem ((Srat X u').mul_mem (hr j) h3) ((Srat X u').inv_mem (hr j'))
  have huniq' : ∀ j j' n, act n (r j) = r j' → j = j' := by
    intro j j' n h
    exact Subtype.ext (huniq j.1 j'.1 n j.2 j'.2 (hrel_act n j j' h))
  have hfund : ∀ t : J, Formalism.L2.SG.HidaSetting.IsSFund X.B.I (ROinf t.1) (FundOf t.1) := by
    intro t
    have h := hFE t.1
    unfold FundOf
    rw [dif_pos h]
    exact h.choose_spec
  have hstabJ : ∀ (t : J) (n : N), act n (r t) = r t ↔ (n : X.B.I.Ginf) ∈ ROinf t.1 := by
    intro t n
    rw [hstab t.1 t.2]
    constructor
    · intro h
      exact ⟨n, rfl, hrel_act n t t h⟩
    · rintro ⟨n', hn', h⟩
      have hnn : n' = n := Subtype.ext hn'
      subst hnn
      apply Quotient.sound
      show (lift n' * ColCl.pt cs cs' (r t))⁻¹ * t.1.pt ∈ Srat X u'
      have e : (lift n' * ColCl.pt cs cs' (r t))⁻¹ * t.1.pt =
          ((t.1.pt)⁻¹ * ColCl.pt cs cs' (r t))⁻¹ * ((lift n' * t.1.pt)⁻¹ * t.1.pt) := by group
      rw [e]
      exact (Srat X u').mul_mem ((Srat X u').inv_mem (hr t)) h
  have := hNc
  have := hCc
  have hΩ' := hΩ ρ
  have hNmem : ∀ s, s ∈ NOcol F0 cs ρ ↔ s ∈ N := by intro s; rw [← hNset]; rfl
  have hint : ∫⁻ y in Ωs ρ, ∑' c, ‖F c y‖ₑ ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) < ⊤ := by
    refine lt_of_le_of_lt (le_of_eq ?_) hbound
    refine lintegral_congr fun y => ?_
    simp only [F, enorm_mul, RCLike.enorm_conj]
    rw [ENNReal.tsum_mul_left]
  obtain ⟨hI, hE⟩ := orbit_unfold (Formalism.L2.SG.ProjRows.muInf X.B.I) N act h1 hmul F hFm hFeq (Ωs ρ) hΩ'.1
    (fun x => by
      obtain ⟨s, hs, hsx⟩ := hΩ'.2.1 x
      exact ⟨⟨s, (hNmem s).1 hs⟩, hsx⟩)
    (fun x hx n hnx => Subtype.ext (hΩ'.2.2 x hx n ((hNmem n).2 n.2) hnx))
    r hcov' huniq' (fun t => FundOf t.1) (fun t => (hfund t).1)
    (fun t x => by
      obtain ⟨s, hs, hsx⟩ := (hfund t).2.1 x
      have hsN : s ∈ N := by
        rw [hstab t.1 t.2] at hs
        obtain ⟨n, rfl, -⟩ := hs
        exact n.2
      exact ⟨⟨s, hsN⟩, (hstabJ t ⟨s, hsN⟩).2 hs, hsx⟩)
    (fun t x hx n hn hnx => Subtype.ext ((hfund t).2.2 x hx n ((hstabJ t n).1 hn) hnx))
    hint
  have hL : (fun y => conj (Ph X u hK T (y, aC cs ρ)) *
      ∑' c : ColCl cs cs' ρ ρ', Ph X u' hK T' ((ColCl.pt cs cs' c)⁻¹ * (y, aC cs ρ))) = fun y => ∑' c, F c y := by
    funext y
    rw [← tsum_mul_left]
  rw [hL]
  refine ⟨hI, ?_⟩
  rw [hE]
  have hterm : ∀ t : J, ∫ y in FundOf t.1, F (r t) y ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) =
      ∫ x in FundOf t.1, Fterm cs hK T T' t.1 ρ x ∂(Formalism.L2.SG.ProjRows.muInf X.B.I) := by
    intro t
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [F, Fterm]
    rw [hPh'rel t.1.pt (ColCl.pt cs cs' (r t)) (hr t)]
  rw [tsum_congr hterm]
  have hsub := tsum_subtype {t : GTerm X u u' F0 F0' what₂ rows' | TermOn cs cs' t ρ ρ'}
    (fun t => ∫ x in FundOf t, Fterm cs hK T T' t ρ x ∂(Formalism.L2.SG.ProjRows.muInf X.B.I))
  refine hsub.trans (tsum_congr fun t => ?_)
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]
end Formalism.L2.SG.Pf.RegroupPf
