-- Prove2me | solution 1 for Formalism.L2.SG.Pf.rowVecC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:12:34.925575+00:00
-- url     : https://prove2.me/submissions/425e973e-38f6-4d23-a9ab-935a02bc09a1

import Mathlib
import Definitions.hex_f9.hex_32.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataForm
import Definitions.hex_d0.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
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
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
attribute [local simp] Formalism.L2.S.ptEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets
  Formalism.L2.SG.MassDataConc Formalism.L2.SG.MassDataForm Formalism.L2.SG.Pf.RowForm MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.Pf
theorem _root_.solution {D : D7} (X : HidaSetting D) (Y : Formalism.L2.SG.Full.Full X) (u u' : D.what₂.Word)
    (vR : Term D u u' (X.Fu u) (Y.what₂ u) → ℝ)
    (i0 i0' : ∀ _ : NumberField.InfinitePlace X.B.I.F, Fin D.R.k) (νq : X.B.I.Ginf → Measure X.B.I.Ginf)
    (κ : Term D u u' (X.Fu u) (Y.what₂ u) → ℕ) (nc : ℝ)
    (hW : WeightConstC X Y u u' (nc * ∏' q, Formalism.L2.SG.DataInst.alpD u u' q))
    (hP : PointRegroupC X Y u u' vR i0 i0' νq κ)
    (hm : 0 < Formalism.MainNotions.S.Cnt.massRows D (X.Fu u) (Y.what₂ u)) (hk : 0 < Formalism.L2.SG.MassDataConc.kapN D)
    (hc : 0 < nc * ∏' q, Formalism.L2.SG.DataInst.alpD u u' q) (hg : 0 < ngFac D) :
    RowVecC X Y u u' vR i0 i0' νq κ nc := by
  intro ρ
  set c := nc * ∏' q, Formalism.L2.SG.DataInst.alpD u u' q with hcdef
  set mR := Formalism.MainNotions.S.Cnt.massRows D (X.Fu u) (Y.what₂ u) with hmR
  set K0 := ngFac D / (Formalism.L2.SG.MassDataConc.kapN D * c) with hK0
  have hK0pos : 0 < K0 := div_pos hg (mul_pos hk hc)
  have hKeq : ngFac D / (Formalism.L2.SG.MassDataConc.kapN D * c * mR) = K0 / mR := by
    rw [hK0, div_div]
  have hpt : ∀ p : Formalism.FourierDecayAlt.TB.Pt D.host.E,
      Formalism.L2.SG.DataInst.rowVec vR κ c ρ p • Formalism.L2.SG.RealObj.VtPt X u u' 1 i0 i0' (Y.FN u) (Y.FN u') νq p =
        ((Real.sqrt (K0 / mR) : ℝ) : ℂ) • ptVal X Y u u' vR i0 i0' νq κ ρ p := by
    intro p
    unfold Formalism.L2.SG.DataInst.rowVec Formalism.L2.SG.RealObj.VtPt Formalism.L2.SG.RealObj.ptOfL ptVal
    cases hp : (Formalism.L2.SG.DataInst.ptOfList (D.R.rS + 1) p : Option (Point D.host.E (D.R.rS + 1))) with
    | none => simp
    | some w =>
      simp only
      by_cases hex : ∃ t : Term D u u' (X.Fu u) (Y.what₂ u), Formalism.L2.SG.DataInst.Elig t ∧ κ t = ρ ∧ t.atPt w
      · obtain ⟨t0, he, -, hat⟩ := hex
        obtain ⟨hφ, hn0, hnW⟩ := hW hc p w hp ⟨t0, he, hat⟩
        have hA : (∑' t : {t : Term D u u' (X.Fu u) (Y.what₂ u) // Formalism.L2.SG.DataInst.Elig t ∧ κ t = ρ ∧ t.atPt w},
            ((Real.sqrt (Formalism.L2.SG.PairVal.massTerm t.1) : ℝ) : ℂ) * Formalism.L2.SG.PairVal.cAt vR t.1 w) =
            (((Real.sqrt mR)⁻¹ : ℝ) : ℂ) *
              ∑' t : {t : Term D u u' (X.Fu u) (Y.what₂ u) // Formalism.L2.SG.DataInst.Elig t ∧ κ t = ρ ∧ t.atPt w},
                ((Real.sqrt (Formalism.MainNotions.S.wRow D (X.Fu u) t.1.lam) : ℝ) : ℂ) * Formalism.L2.SG.PairVal.cAt vR t.1 w := by
          rw [← tsum_mul_left]
          refine tsum_congr fun t => ?_
          have hmt : Formalism.L2.SG.PairVal.massTerm t.1 = Formalism.MainNotions.S.wRow D (X.Fu u) t.1.lam / mR := rfl
          rw [hmt, Real.sqrt_div' _ hm.le]
          push_cast
          ring
        rw [hA, smul_smul, smul_smul, hnW]
        congr 1
        have e1 : Real.sqrt (K0 * (Formalism.MainNotions.S.LocalSplitGroups.n0 c (D.mem u).A.T (D.mem u').A.T w *
            Formalism.L2.SG.DataInst.phi (D := D) (D.R.rS + 1) p ^ 2)) =
            Real.sqrt K0 * Real.sqrt (Formalism.MainNotions.S.LocalSplitGroups.n0 c (D.mem u).A.T (D.mem u').A.T w) *
              Formalism.L2.SG.DataInst.phi (D := D) (D.R.rS + 1) p := by
          rw [Real.sqrt_mul hK0pos.le, Real.sqrt_mul hn0.le, Real.sqrt_sq hφ.le]
          ring
        have e2 : Real.sqrt (K0 / mR) = Real.sqrt K0 / Real.sqrt mR := Real.sqrt_div' _ hm.le
        rw [e1, e2]
        have h1 : Real.sqrt (Formalism.MainNotions.S.LocalSplitGroups.n0 c (D.mem u).A.T (D.mem u').A.T w) ≠ 0 := (Real.sqrt_pos.mpr hn0).ne'
        have h2 : Real.sqrt mR ≠ 0 := (Real.sqrt_pos.mpr hm).ne'
        have h3 : Formalism.L2.SG.DataInst.phi (D := D) (D.R.rS + 1) p ≠ 0 := hφ.ne'
        have h1' : ((Real.sqrt (Formalism.MainNotions.S.LocalSplitGroups.n0 c (D.mem u).A.T (D.mem u').A.T w) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1
        have h2' : ((Real.sqrt mR : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h2
        have h3' : ((Formalism.L2.SG.DataInst.phi (D := D) (D.R.rS + 1) p : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h3
        push_cast
        field_simp
      · have hE : IsEmpty {t : Term D u u' (X.Fu u) (Y.what₂ u) // Formalism.L2.SG.DataInst.Elig t ∧ κ t = ρ ∧ t.atPt w} :=
          ⟨fun t => hex ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩⟩
        simp [tsum_empty]
  calc ∑' p : Formalism.FourierDecayAlt.TB.Pt D.host.E,
        Formalism.L2.SG.DataInst.rowVec vR κ c ρ p • Formalism.L2.SG.RealObj.VtPt X u u' 1 i0 i0' (Y.FN u) (Y.FN u') νq p
      = ∑' p : Formalism.FourierDecayAlt.TB.Pt D.host.E, ((Real.sqrt (K0 / mR) : ℝ) : ℂ) • ptVal X Y u u' vR i0 i0' νq κ ρ p :=
        tsum_congr hpt
    _ = ((Real.sqrt (K0 / mR) : ℝ) : ℂ) • ∑' p : Formalism.FourierDecayAlt.TB.Pt D.host.E, ptVal X Y u u' vR i0 i0' νq κ ρ p :=
        tsum_const_smul'' _
    _ = ((Real.sqrt (K0 / mR) : ℝ) : ℂ) • clsVec X Y u u' vR i0 i0' νq κ ρ := by rw [hP ρ]
    _ = _ := by rw [hKeq]
end Formalism.L2.SG.Pf
