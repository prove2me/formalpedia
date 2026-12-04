-- Prove2me | solution 1 for Formalism.L2.SG.Pf.SlabCount.countC_of_leviFin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T20:36:09.444988+00:00
-- url     : https://prove2.me/submissions/af47168b-c6b8-4422-bf86-714279e9add3

import Definitions.hex_a0.hex_9e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabCountPfSteps
import Definitions.hex_3e.hex_8b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ChiTrivOut
import Definitions.hex_1d.hex_3c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabCountPf
import Theorems.hex_5a.hex_7c.Thm_Formalism_L2_SG_Pf_SlabCount_gterm_eq_of
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_70.hex_5a.Thm_Formalism_L2_SG_Pf_Level_psiProd_holds
import Theorems.hex_c8.hex_fb.Thm_Formalism_L2_SG_Pf_Level_ratLevi_holds
import Theorems.hex_2e.hex_9a.Thm_Formalism_L2_SG_Pf_RegroupPf_nlam_srat
import Theorems.hex_75.hex_55.Thm_Formalism_L2_SG_Pf_SlabCount_tsum_comp_le_of_fibre
import Theorems.hex_11.hex_b1.Thm_Formalism_L2_SG_Pf_Slab_enorm_ph_right
import Theorems.hex_73.hex_b3.Thm_Formalism_L2_SG_Pf_phWellDef_holds
import Theorems.hex_60.hex_ad.Thm_Formalism_L2_SG_Pf_psiProd_holds
import Theorems.hex_2e.hex_2b.Thm_Formalism_L2_SG_Pf_ratLevi_holds
import Theorems.hex_fd.hex_88.Thm_Formalism_L2_SG_PoincareInHH_Cut_phLeftInv_of
import Theorems.hex_ab.hex_26.Thm_Formalism_L2_SG_TermOp_ratLink_mem
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_cd.hex_83.Thm_Formalism_MainNotions_OnePlaceEstimates_GridOK_exists
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_3c.hex_32.Thm_Formalism_NormUnitaryCountingLemmas_NU_rep
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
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
import Theorems.hex_88.hex_99.Thm_P2M_Formalism_L2_SG_Pf_nilradical_conj_level__bd15f1846c29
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SlabCount
open Formalism.L2.SG.FoldBound Formalism.L2.SG.PoincareSeriesSquareIntegrable NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermOp
  Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PoincareInHH.Cut Formalism.L2.SG.TermOp.KExpCut Formalism.L2.SG.Full
  Formalism.L2.SG.Pf.Slab
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf.SlabCount
theorem _root_.solution (hL : LeviFinC) : CountC := by
  intro D X Y u u'
  obtain ⟨F, hF⟩ := hL D X Y u'
  refine ⟨((∑ Λ₁ ∈ Y.what₂ u', ∑ Λ₂ ∈ Y.what₂ u', (F Λ₁ Λ₂).card : ℕ) : ℝ≥0∞), ENNReal.natCast_ne_top _, ?_⟩
  intro T T' Λ hΛ E hE x
  have hWD : PhWellDef X u Y.hK := Formalism.L2.SG.Pf.phWellDef_holds X u
  have hWD' : PhWellDef X u' Y.hK := Formalism.L2.SG.Pf.phWellDef_holds X u'
  have hLI : PhLeftInv X u Y.hK :=
    phLeftInv_of X u Y.hK hWD (Formalism.L2.SG.Pf.ratLevi_holds X u) (Formalism.L2.SG.Pf.psiProd_holds X u)
  have hLI' : PhLeftInv X u' Y.hK :=
    phLeftInv_of X u' Y.hK hWD' (Formalism.L2.SG.Pf.ratLevi_holds X u') (Formalism.L2.SG.Pf.psiProd_holds X u')

  let I := Σ t : {t : GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u') // t.lam = Λ}, E t.1
  have hlift : ∀ i : I, ∃ (xm : X.B.I.GA) (nm : (VS D).V ≃ₗ[D.host.E] (VS D).V),
      RatLink X xm nm ∧ (i.2 : X.B.I.Ginf) = xm.1 ∧ nm ∈ NLam Λ (lf D (X.Fu u)) := by
    intro i
    have hm : (i.2 : X.B.I.Ginf) ∈ ROset X (X.Fu u) (X.Fu u) Λ Λ 1 := (hE i.1.1 i.1.2).1 i.2.2
    obtain ⟨xm, nm, h1, h2, h3, -⟩ := hm
    exact ⟨xm, nm, h1, h2, h3⟩
  choose xm nm hxm hmx hnm using hlift

  let g : I → X.B.I.GA := fun i => (i.1.1.pt)⁻¹ * xm i
  have hg : ∀ i : I, RatLink X (g i) ((i.1.1.lin)⁻¹ * nm i) := fun i =>
    Formalism.L2.SG.TermOp.Vanish.ratLink_mul X (Formalism.L2.SG.TermOp.Vanish.ratLink_inv X i.1.1.rep.2.1) (hxm i)
  have hgr : ∀ i : I, g i ∈ Formalism.MainNotions.LeviCoordinates.rr_GF X.B.I := fun i => ratLink_mem X (hg i)
  have hdec : ∀ i : I, ∃ p : (Srat X u') × (Y.Dt u'), (p.1 : X.B.I.GA) * (p.2 : X.B.I.GA) = g i :=
    fun i => ((Y.reps u').2 (g i) (hgr i)).exists
  choose p hp using hdec
  let φ : I → Y.Dt u' := fun i => (p i).2
  let G : Y.Dt u' → ℝ≥0∞ := fun δ => ‖Ph X u' Y.hK T' ((δ : X.B.I.GA) * (x, aB Y u Λ))‖ₑ

  have hκ : ∀ i : I, (aB Y u Λ)⁻¹ * (xm i).2 * aB Y u Λ ∈ X.K2 := by
    intro i
    have hn : nm i ∈ NLam ((Y.cs u).lamOf ((Y.cs u).base Λ)) (lf D (X.Fu u)) := by
      rw [(Y.cs u).base_lam Λ hΛ]; exact hnm i
    exact (Formalism.L2.SG.Pf.nilradical_conj_level' D X Y u ((Y.cs u).base Λ) (xm i) (nm i) hn (hxm i)).1
  have e1 : ∀ i : I, ((i.2 : X.B.I.Ginf) * x, aB Y u Λ) = xm i * (x, (xm i).2⁻¹ * aB Y u Λ) := by
    intro i
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_mul]; rw [hmx i]
    · simp only [Prod.snd_mul]; group
  have e2 : ∀ i : I, ((x, aB Y u Λ) : X.B.I.GA) =
      (x, (xm i).2⁻¹ * aB Y u Λ) * (1, (aB Y u Λ)⁻¹ * (xm i).2 * aB Y u Λ) := by
    intro i
    refine Prod.ext ?_ ?_
    · simp only [Prod.fst_mul, mul_one]
    · simp only [Prod.snd_mul]; group
  have hA : ∀ i : I, ‖Ph X u Y.hK T ((i.2 : X.B.I.Ginf) * x, aB Y u Λ)‖ₑ = ‖Ph X u Y.hK T (x, aB Y u Λ)‖ₑ := by
    intro i
    rw [e1 i, hLI T _ (Formalism.L2.SG.Pf.RegroupPf.nlam_srat u Λ (hxm i) (hnm i))]
    conv_rhs => rw [e2 i]
    rw [enorm_ph_right Y.hK hWD T _ _ (hκ i)]
  have hB : ∀ i : I, ‖Ph X u' Y.hK T' (i.1.1.pt⁻¹ * ((i.2 : X.B.I.Ginf) * x, aB Y u Λ))‖ₑ = G (φ i) := by
    intro i
    show _ = ‖Ph X u' Y.hK T' (((p i).2 : X.B.I.GA) * (x, aB Y u Λ))‖ₑ
    rw [e1 i, ← mul_assoc, show i.1.1.pt⁻¹ * xm i = g i from rfl, ← hp i, mul_assoc,
      hLI' T' _ (p i).1.2]
    conv_rhs => rw [e2 i, ← mul_assoc]
    rw [enorm_ph_right Y.hK hWD' T' _ _ (hκ i)]

  have hfib : ∀ k : Y.Dt u', ∃ (S : Finset (Submodule (𝓞 D.host.E) (VS D).V × ((VS D).V ≃ₗ[D.host.E] (VS D).V)))
      (e : I → Submodule (𝓞 D.host.E) (VS D).V × ((VS D).V ≃ₗ[D.host.E] (VS D).V)),
      S.card ≤ ∑ Λ₁ ∈ Y.what₂ u', ∑ Λ₂ ∈ Y.what₂ u', (F Λ₁ Λ₂).card ∧
      ∀ i, φ i = k → e i ∈ S ∧ ∀ j, φ j = k → e i = e j → i = j := by
    intro k
    by_cases h0 : ∃ i0, φ i0 = k
    swap
    · exact ⟨∅, fun _ => (⊥, 1), by simp, fun i hi => absurd ⟨i, hi⟩ h0⟩
    obtain ⟨i0, hi0⟩ := h0
    let σ : I → (VS D).V ≃ₗ[D.host.E] (VS D).V := fun i =>
      ((i0.1.1.lin)⁻¹ * nm i0) * ((i.1.1.lin)⁻¹ * nm i)⁻¹
    let e : I → Submodule (𝓞 D.host.E) (VS D).V × ((VS D).V ≃ₗ[D.host.E] (VS D).V) := fun i =>
      (i.1.1.lam', if h : ∃ f ∈ F i0.1.1.lam' i.1.1.lam', f⁻¹ * σ i ∈ NLam i.1.1.lam' (lf D (X.Fu u'))
        then h.choose else 1)
    have hex : ∀ i, φ i = k →
        ∃ f ∈ F i0.1.1.lam' i.1.1.lam', f⁻¹ * σ i ∈ NLam i.1.1.lam' (lf D (X.Fu u')) := by
      intro i hi
      refine hF _ i0.1.1.mem' _ i.1.1.mem' (σ i) (g i0 * (g i)⁻¹)
        (Formalism.L2.SG.TermOp.Vanish.ratLink_mul X (hg i0) (Formalism.L2.SG.TermOp.Vanish.ratLink_inv X (hg i))) ?_ ?_ ?_
      · have h0 := i0.1.1.rep.2.2.1
        have h1 := i.1.1.rep.2.2.1
        exact (Formalism.HermitianLatticesTheory.isom (VS D).hT).mul_mem
          ((Formalism.HermitianLatticesTheory.isom (VS D).hT).mul_mem ((Formalism.HermitianLatticesTheory.isom (VS D).hT).inv_mem h0) (hnm i0).1.1)
          ((Formalism.HermitianLatticesTheory.isom (VS D).hT).inv_mem
            ((Formalism.HermitianLatticesTheory.isom (VS D).hT).mul_mem ((Formalism.HermitianLatticesTheory.isom (VS D).hT).inv_mem h1) (hnm i).1.1))
      · have hpe : ((p i0).2 : X.B.I.GA) = ((p i).2 : X.B.I.GA) :=
          congrArg Subtype.val (hi0.trans hi.symm)
        have hgg : g i0 * (g i)⁻¹ = ((p i0).1 : X.B.I.GA) * ((p i).1 : X.B.I.GA)⁻¹ := by
          rw [← hp i0, ← hp i, hpe]; group
        rw [hgg]
        exact (Srat X u').mul_mem (p i0).1.2 ((Srat X u').inv_mem (p i).1.2)
      · have hs : σ i = (i0.1.1.lin)⁻¹ * (nm i0 * ((nm i)⁻¹ * i.1.1.lin)) := by
          simp only [σ, mul_inv_rev, inv_inv, mul_assoc]
        have ht : Formalism.HermitianLatticesTheory.gmap i.1.1.lin i.1.1.lam' = Λ := i.1.1.rep.2.2.2.1.trans i.1.2
        have ht0 : Formalism.HermitianLatticesTheory.gmap i0.1.1.lin i0.1.1.lam' = Λ := i0.1.1.rep.2.2.2.1.trans i0.1.2
        rw [hs, Formalism.L2.SG.Pf.gmap_mul, Formalism.L2.SG.Pf.gmap_mul, Formalism.L2.SG.Pf.gmap_mul, ht,
          (Formalism.L2.SG.Pf.nlam_inv (hnm i)).1.2, (hnm i0).1.2]
        exact Formalism.L2.SG.Pf.gmap_inv ht0
    refine ⟨(Y.what₂ u').biUnion (fun Λ₂ => (F i0.1.1.lam' Λ₂).image (fun f => (Λ₂, f))), e, ?_, ?_⟩
    · calc ((Y.what₂ u').biUnion (fun Λ₂ => (F i0.1.1.lam' Λ₂).image (fun f => (Λ₂, f)))).card
          ≤ ∑ Λ₂ ∈ Y.what₂ u', ((F i0.1.1.lam' Λ₂).image (fun f => (Λ₂, f))).card := Finset.card_biUnion_le
        _ ≤ ∑ Λ₂ ∈ Y.what₂ u', (F i0.1.1.lam' Λ₂).card := Finset.sum_le_sum fun _ _ => Finset.card_image_le
        _ ≤ ∑ Λ₁ ∈ Y.what₂ u', ∑ Λ₂ ∈ Y.what₂ u', (F Λ₁ Λ₂).card :=
          Finset.single_le_sum (f := fun Λ₁ => ∑ Λ₂ ∈ Y.what₂ u', (F Λ₁ Λ₂).card) (fun _ _ => Nat.zero_le _)
            i0.1.1.mem'
    · intro i hi
      have hei : e i = (i.1.1.lam', (hex i hi).choose) := by
        simp only [e, dif_pos (hex i hi)]
      refine ⟨?_, ?_⟩
      · rw [hei]
        exact Finset.mem_biUnion.2 ⟨i.1.1.lam', i.1.1.mem', Finset.mem_image.2 ⟨_, (hex i hi).choose_spec.1, rfl⟩⟩
      intro j hj hij
      have hej : e j = (j.1.1.lam', (hex j hj).choose) := by
        simp only [e, dif_pos (hex j hj)]
      rw [hei, hej] at hij
      have hl' : i.1.1.lam' = j.1.1.lam' := congrArg Prod.fst hij
      have hf : (hex i hi).choose = (hex j hj).choose := congrArg Prod.snd hij
      have hνi := (hex i hi).choose_spec.2
      have hνj := (hex j hj).choose_spec.2
      rw [← hf, ← hl'] at hνj
      have hν : i.1.1.lin⁻¹ * nm i * ((nm j)⁻¹ * j.1.1.lin) ∈ NLam i.1.1.lam' (lf D (X.Fu u')) := by
        have := Formalism.L2.SG.Pf.nlam_mul (Formalism.L2.SG.Pf.nlam_inv hνi) hνj
        have hq : ((hex i hi).choose⁻¹ * σ i)⁻¹ * ((hex i hi).choose⁻¹ * σ j) =
            i.1.1.lin⁻¹ * nm i * ((nm j)⁻¹ * j.1.1.lin) := by
          simp only [σ]; group
        rwa [hq] at this
      obtain ⟨ti, mi⟩ := i
      obtain ⟨tj, mj⟩ := j
      have hnΛ : nm ⟨tj, mj⟩ * (nm ⟨ti, mi⟩)⁻¹ ∈ NLam ti.1.lam (lf D (X.Fu u)) := by
        rw [ti.2]; exact Formalism.L2.SG.Pf.nlam_mul (hnm _) (Formalism.L2.SG.Pf.nlam_inv (hnm _))
      have htt : ti = tj := Subtype.ext (gterm_eq_of (ti.2.trans tj.2.symm) hl' _ _ hnΛ hν (by group))
      subst htt

      have hr : ((xm ⟨ti, mi⟩ * (xm ⟨ti, mj⟩)⁻¹).1 : X.B.I.Ginf) ∈
          ROsub X (X.Fu u) (X.Fu u') ti.1.lam ti.1.lam' ti.1.lin := by
        refine ⟨xm ⟨ti, mi⟩ * (xm ⟨ti, mj⟩)⁻¹, nm ⟨ti, mi⟩ * (nm ⟨ti, mj⟩)⁻¹,
          Formalism.L2.SG.TermOp.Vanish.ratLink_mul X (hxm _) (Formalism.L2.SG.TermOp.Vanish.ratLink_inv X (hxm _)), rfl,
          ?_, ?_⟩
        · rw [ti.2]; exact Formalism.L2.SG.Pf.nlam_mul (hnm _) (Formalism.L2.SG.Pf.nlam_inv (hnm _))
        · convert hν using 1
          all_goals rfl
      have hT := hE ti.1 ti.2
      obtain ⟨q, -, hq⟩ := hT.2 (mi : X.B.I.Ginf) (hT.1 mi.2)
      have h1 := hq ⟨1, mi⟩ (one_mul _)
      have h2 := hq ⟨⟨_, hr⟩, mj⟩ (by
        show (xm ⟨ti, mi⟩ * (xm ⟨ti, mj⟩)⁻¹).1 * (mj : X.B.I.Ginf) = mi
        rw [Prod.fst_mul, Prod.fst_inv, hmx ⟨ti, mi⟩, hmx ⟨ti, mj⟩]
        group)
      have hm : mj = mi := congrArg Prod.snd (h2.trans h1.symm)
      rw [hm]

  have hsig : (∑' t : {t : GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u') // t.lam = Λ}, ∑' m : E t.1,
        ‖Ph X u Y.hK T ((m : X.B.I.Ginf) * x, aB Y u Λ)‖ₑ *
          ‖Ph X u' Y.hK T' (t.1.pt⁻¹ * ((m : X.B.I.Ginf) * x, aB Y u Λ))‖ₑ) =
      ∑' i : I, ‖Ph X u Y.hK T ((i.2 : X.B.I.Ginf) * x, aB Y u Λ)‖ₑ *
          ‖Ph X u' Y.hK T' (i.1.1.pt⁻¹ * ((i.2 : X.B.I.Ginf) * x, aB Y u Λ))‖ₑ :=
    (ENNReal.tsum_sigma' (fun i : I => ‖Ph X u Y.hK T ((i.2 : X.B.I.Ginf) * x, aB Y u Λ)‖ₑ *
          ‖Ph X u' Y.hK T' (i.1.1.pt⁻¹ * ((i.2 : X.B.I.Ginf) * x, aB Y u Λ))‖ₑ)).symm
  rw [hsig]
  calc ∑' i : I, ‖Ph X u Y.hK T ((i.2 : X.B.I.Ginf) * x, aB Y u Λ)‖ₑ *
          ‖Ph X u' Y.hK T' (i.1.1.pt⁻¹ * ((i.2 : X.B.I.Ginf) * x, aB Y u Λ))‖ₑ
      = ∑' i : I, ‖Ph X u Y.hK T (x, aB Y u Λ)‖ₑ * G (φ i) := tsum_congr fun i => by rw [hA i, hB i]
    _ = ‖Ph X u Y.hK T (x, aB Y u Λ)‖ₑ * ∑' i : I, G (φ i) := ENNReal.tsum_mul_left
    _ ≤ ‖Ph X u Y.hK T (x, aB Y u Λ)‖ₑ *
          (((∑ Λ₁ ∈ Y.what₂ u', ∑ Λ₂ ∈ Y.what₂ u', (F Λ₁ Λ₂).card : ℕ) : ℝ≥0∞) * ∑' δ : Y.Dt u', G δ) :=
        by gcongr; exact tsum_comp_le_of_fibre φ G _ hfib
    _ = _ := by rw [mul_left_comm]
end Formalism.L2.SG.Pf.SlabCount
