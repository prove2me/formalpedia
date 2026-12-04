-- Prove2me | solution 1 for Formalism.L2.SG.Pf.RowForm.torsorC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:23:02.356835+00:00
-- url     : https://prove2.me/submissions/e8fabc67-21df-4ad4-b47e-a3a4d64104cc

import Mathlib
import Definitions.hex_d0.hex_53.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence
import Definitions.hex_e7.hex_a2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowFrameCoherence_Torsor
import Theorems.hex_47.hex_a9.Thm_Formalism_L2_SG_Pf_RowForm_TorsorStructure_torsor_G_gener
import Theorems.hex_73.hex_46.Thm_Formalism_L2_SG_Pf_RowForm_TorsorStructure_torsor_lam
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_73.hex_76.Thm_Formalism_L2_S_ptEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.RowForm
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.HidaSetting MeasureTheory
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D) (Y : Formalism.L2.SG.Full.Full X) (u u' : D.what₂.Word)
  (vR : Term D u u' (X.Fu u) (Y.what₂ u) → ℝ)
  (i0 i0' : ∀ _ : NumberField.InfinitePlace X.B.I.F, Fin D.R.k) (νq : X.B.I.Ginf → Measure X.B.I.Ginf)
  (κ : Term D u u' (X.Fu u) (Y.what₂ u) → ℕ)
open TorsorStructure
namespace Formalism.L2.SG.Pf.RowForm
theorem _root_.solution (hRL : Formalism.L2.SG.DataInst.RowLabel κ) (hI : LiftIotaFreeC X Y u u')
    (hM : LiftMassC X Y u u') (hC : LiftRowCohC X Y u u') : TorsorC X Y u u' vR i0 i0' νq κ := by
  intro ρ
  have hw' : ∀ Λ, 0 ≤ Formalism.MainNotions.S.wRow D (X.Fu u') Λ := fun Λ => by
    unfold Formalism.MainNotions.S.wRow; positivity
  have hw : ∀ Λ, 0 ≤ Formalism.MainNotions.S.wRow D (X.Fu u) Λ := fun Λ => by
    unfold Formalism.MainNotions.S.wRow; positivity
  have hlift : ∀ (R : Formalism.L2.SG.TermOp.Rw (Y.what₂ u) (Y.what₂ u') Y.TR) (s0 : LiftT X Y u u' κ R ρ)
      (t : ClassT X Y u u' κ ρ), ∃ s : LiftT X Y u u' κ R ρ, s.1.toTerm = t.1 := by
    intro R s0 t
    have he0 := torsor_elig s0
    have hsc : Formalism.L2.SG.Corank.TermScal D s0.1.toTerm t.1 :=
      (hRL _ _ he0 t.2.1).mp (s0.2.2.2.2.trans t.2.2.symm)
    obtain ⟨s', hs't, hs'r⟩ := hC s0.1 t.1 he0 t.2.1 hsc
    have hel : Formalism.L2.SG.DataInst.Elig s'.toTerm := by rw [hs't]; exact t.2.1
    obtain ⟨hG, hgen⟩ := torsor_G_gener s' hel
    have hk : κ s'.toTerm = ρ := by rw [hs't]; exact t.2.2
    exact ⟨⟨s', hG, hgen, hs'r.trans s0.2.2.2.1, hk⟩, hs't⟩
  let hE : ∀ R, LiftT X Y u u' κ R ρ → (LiftT X Y u u' κ R ρ ≃ ClassT X Y u u' κ ρ) := fun R s0 =>
    Equiv.ofBijective torsor_toCls
      ⟨fun s s' h => Subtype.ext (hI s.1 s'.1 (torsor_elig s) (congrArg Subtype.val h)
          (s.2.2.2.1.trans s'.2.2.2.1.symm)),
        fun t => by
          obtain ⟨s, hs⟩ := hlift R s0 t
          exact ⟨s, Subtype.ext hs⟩⟩
  have hF : ∀ R, liftVal X Y u u' vR i0 i0' νq κ R ρ =
      if Nonempty (LiftT X Y u u' κ R ρ) then
        ((Real.sqrt (Formalism.MainNotions.S.wRow D (X.Fu u') R.2.1.1) : ℝ) : ℂ) • clsVec X Y u u' vR i0 i0' νq κ ρ
      else 0 := by
    intro R
    split_ifs with h
    · obtain ⟨s0⟩ := h
      unfold liftVal clsVec
      rw [← tsum_const_smul'', ← (hE R s0).tsum_eq]
      refine tsum_congr fun s => ?_
      rw [smul_smul]
      congr 1
      have hl := (torsor_lam s).2
      have key : (((Real.sqrt (Formalism.MainNotions.S.wRow D (X.Fu u) s.1.lam * Formalism.MainNotions.S.wRow D (X.Fu u') s.1.lam')) : ℝ) : ℂ) *
          Formalism.L2.SG.PairVal.cTerm vR s.1.toTerm =
          ((Real.sqrt (Formalism.MainNotions.S.wRow D (X.Fu u') R.2.1.1) : ℝ) : ℂ) *
            ((((Real.sqrt (Formalism.MainNotions.S.wRow D (X.Fu u) s.1.lam)) : ℝ) : ℂ) *
              Formalism.L2.SG.PairVal.cTerm vR s.1.toTerm) := by
        rw [Real.sqrt_mul (hw _), hl]; push_cast; ring
      exact key
    · haveI : IsEmpty (LiftT X Y u u' κ R ρ) := not_nonempty_iff.mp h
      unfold liftVal
      exact tsum_empty
  by_cases hcl : Nonempty (ClassT X Y u u' κ ρ)
  · obtain ⟨t0⟩ := hcl
    let g : Formalism.L2.SG.TermOp.Rw (Y.what₂ u) (Y.what₂ u') Y.TR → ℝ := fun R =>
      if Nonempty (LiftT X Y u u' κ R ρ) then Formalism.MainNotions.S.wRow D (X.Fu u') R.2.1.1 else 0
    have hnorm : ∀ R, ‖liftVal X Y u u' vR i0 i0' νq κ R ρ‖ ^ 2 =
        g R * ‖clsVec X Y u u' vR i0 i0' νq κ ρ‖ ^ 2 := by
      intro R
      simp only [g]
      rw [hF R]
      split_ifs with h
      · rw [norm_smul, mul_pow, Complex.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hw' _)]
      · simp
    let S : Set (Formalism.L2.SG.TermOp.Rw (Y.what₂ u) (Y.what₂ u') Y.TR) :=
      {R | Nonempty (LiftT X Y u u' κ R ρ)}
    have hlift0 : ∀ s : {s : Formalism.L2.SG.TermOp.GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u') //
        s.toTerm = t0.1}, LiftT X Y u u' κ ((Y.tO u u').rowOf s.1) ρ := fun s => by
      have hel : Formalism.L2.SG.DataInst.Elig s.1.toTerm := by rw [s.2]; exact t0.2.1
      obtain ⟨hG, hgen⟩ := torsor_G_gener s.1 hel
      have hk : κ s.1.toTerm = ρ := by rw [s.2]; exact t0.2.2
      exact ⟨s.1, hG, hgen, rfl, hk⟩
    let e2 : {s : Formalism.L2.SG.TermOp.GTerm X u u' (X.Fu u) (X.Fu u') (Y.what₂ u) (Y.what₂ u') //
        s.toTerm = t0.1} ≃ S :=
      Equiv.ofBijective (fun s => ⟨(Y.tO u u').rowOf s.1, ⟨hlift0 s⟩⟩)
        ⟨fun s s' h => by
            have hr : (Y.tO u u').rowOf s.1 = (Y.tO u u').rowOf s'.1 := congrArg Subtype.val h
            have hel : Formalism.L2.SG.DataInst.Elig s.1.toTerm := by rw [s.2]; exact t0.2.1
            exact Subtype.ext (hI s.1 s'.1 hel (s.2.trans s'.2.symm) hr),
          fun R => by
            obtain ⟨s1⟩ := R.2
            obtain ⟨s, hs⟩ := hlift R.1 s1 t0
            exact ⟨⟨s.1, hs⟩, Subtype.ext s.2.2.2.1⟩⟩
    have hmass := hM t0.1 t0.2.1
    have hsumg : ∑' R, g R = 1 := by
      have h1 : ∑' R, g R = ∑' x : S, Formalism.MainNotions.S.wRow D (X.Fu u') x.1.2.1.1 := by
        rw [tsum_subtype S (fun R => Formalism.MainNotions.S.wRow D (X.Fu u') R.2.1.1)]
        refine tsum_congr fun R => ?_
        simp only [g, S, Set.indicator_apply, Set.mem_setOf_eq]
      rw [h1, ← e2.tsum_eq]
      exact hmass
    have hg0 : ∀ R, 0 ≤ g R := fun R => by
      simp only [g]; split_ifs
      · exact hw' _
      · exact le_rfl
    have hsum : Summable g := by
      by_contra hns
      rw [tsum_eq_zero_of_not_summable hns] at hsumg
      norm_num at hsumg
    refine ⟨?_, ?_⟩
    · simp_rw [hnorm]
      exact hsum.mul_right _
    · simp_rw [hnorm]
      rw [tsum_mul_right, hsumg, one_mul]
  · haveI : IsEmpty (ClassT X Y u u' κ ρ) := not_nonempty_iff.mp hcl
    have hC0 : clsVec X Y u u' vR i0 i0' νq κ ρ = 0 := by
      unfold clsVec; exact tsum_empty
    have hF0 : ∀ R, liftVal X Y u u' vR i0 i0' νq κ R ρ = 0 := by
      intro R
      rw [hF R, if_neg]
      rintro ⟨s⟩
      exact hcl ⟨torsor_toCls s⟩
    simp [hF0, hC0]
end Formalism.L2.SG.Pf.RowForm
