-- Prove2me | solution 1 for Formalism.L2.SG.GoodFamilyMass.N_perp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:05:38.785789+00:00
-- url     : https://prove2.me/submissions/18550e41-d666-4ca3-b8bd-78f900226b1d

import Mathlib
import Definitions.hex_ea.hex_29.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GoodFamilyMassFormula
import Definitions.hex_fe.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IsUnitaryAndFixesFramesOfMemComplementUnitary
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_5f.hex_51.Thm_Formalism_DoubleCosetMeasures_P_Phase_blk_revF
import Theorems.hex_30.hex_99.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_revF
import Theorems.hex_c2.hex_12.Thm_Formalism_DoubleCosetMeasures_P_Phase_revF_val
import Theorems.hex_29.hex_6d.Thm_Formalism_FourierDecayAlt_P_A5x5_mv_apply
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_d8.hex_29.Thm_Formalism_MainNotions_KappaEndpoints_NgmInt_mul
import Theorems.hex_46.hex_75.Thm_Formalism_MainNotions_KappaEndpoints_NgmLP_mul
import Theorems.hex_f5.hex_26.Thm_Formalism_MainNotions_KappaEndpoints_NgmLow_mul
import Theorems.hex_2a.hex_72.Thm_Formalism_MainNotions_KappaEndpoints_NgmUP_mul__2a7299
import Theorems.hex_a3.hex_fd.Thm_Formalism_MainNotions_KappaEndpoints_NgmUp_mul
import Theorems.hex_75.hex_03.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_smul
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e8.hex_47.Thm_Formalism_SL_P_SphereChartDerivatives_sn_cast
import Theorems.hex_90.hex_4e.Thm_Formalism_SL_P_SphereChartDerivatives_sn_last
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.GoodFamilyMass
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG Formalism.MainNotions.BridgeLemma
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r : ℕ}
namespace Formalism.L2.SG.GoodFamilyMass
theorem _root_.solution (Fr : FrameD H r) {s : V ≃ₗ[E] V} (hs : s ∈ Fr.N) {v : V} (hv : v ∈ H.perp (H.X Fr.f)) :
    s v ∈ H.perp (H.X Fr.f) ∧ s v - v ∈ H.X Fr.f := by
  have hiso : ∀ x ∈ H.X Fr.f, ∀ y ∈ H.X Fr.f, H.h x y = 0 := by
    have hgen : ∀ a b : Fin r, H.h (Fr.f a.castSucc) (Fr.f b.castSucc) = 0 := fun a b =>
      Fr.h_iso _ _ (Or.inl (Fin.castSucc_ne_last a))
    have hleft : ∀ y ∈ H.X Fr.f, ∀ b : Fin r, H.h y (Fr.f b.castSucc) = 0 := by
      intro y hy b
      unfold Formalism.MainNotions.S.Loc.HermSp.X at hy
      induction hy using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨a, rfl⟩ := hz
        exact hgen a b
      | zero => simpa using H.h_smul_left 0 0 (Fr.f b.castSucc)
      | add u w _ _ hu hw => rw [H.h_add_left, hu, hw, add_zero]
      | smul c u _ hu => rw [H.h_smul_left, hu, mul_zero]
    intro x hx y hy
    have hx2 : ∀ b : Fin r, H.h (Fr.f b.castSucc) y = 0 := fun b => by
      rw [H.h_herm, hleft y hy b, map_zero]
    unfold Formalism.MainNotions.S.Loc.HermSp.X at hx
    induction hx using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨a, rfl⟩ := hz
      exact hx2 a
    | zero => simpa using H.h_smul_left 0 0 y
    | add u w _ _ hu hw => rw [H.h_add_left, hu, hw, add_zero]
    | smul c u _ hu => rw [H.h_smul_left, hu, mul_zero]
  have hXp : ∀ x ∈ H.X Fr.f, x ∈ H.perp (H.X Fr.f) := fun x hx y hy => hiso x hx y hy
  have hFr : Fr.Fj r = H.X Fr.f := by
    unfold FrameD.Fj Formalism.MainNotions.S.Loc.HermSp.X
    congr 1
    ext w
    simp [FrameD.e]
  have hF0 : Fr.Fj 0 = ⊥ := by simp [FrameD.Fj]
  have hFmono : ∀ j, Fr.Fj (j - 1) ≤ Fr.Fj j := fun j =>
    Submodule.span_mono (Set.image_mono fun a (ha : a.val < j - 1) => (show a.val < j by omega))
  have hFsucc : ∀ j, Fr.Fj j ≤ Fr.Fj (j + 1) := fun j => by simpa using hFmono (j + 1)
  have gen : ∀ g ∈ Fr.NSet, (∀ y ∈ H.X Fr.f, g y ∈ H.X Fr.f) ∧ (∀ y ∈ H.X Fr.f, g⁻¹ y ∈ H.X Fr.f) := by
    intro g hg
    obtain ⟨_, hgF, _⟩ := hg
    have pres : ∀ j, j ≤ r → ∀ w ∈ Fr.Fj j, g w ∈ Fr.Fj j := fun j hj w hw => by
      have h1 := (Fr.Fj j).add_mem hw (hFmono j (hgF j hj w hw))
      simpa using h1
    have presinv : ∀ j, j ≤ r → ∀ w ∈ Fr.Fj j, g⁻¹ w ∈ Fr.Fj j := by
      intro j
      induction j with
      | zero =>
        intro _ w hw
        rw [hF0, Submodule.mem_bot] at hw
        rw [hw, map_zero]
        exact zero_mem _
      | succ j ih =>
        intro hj w hw
        have h1 : g w - w ∈ Fr.Fj j := by simpa using hgF (j + 1) hj w hw
        have h2 : g⁻¹ (g w - w) ∈ Fr.Fj j := ih (by omega) _ h1
        have h3 : g⁻¹ w = w - g⁻¹ (g w - w) := by
          rw [map_sub, LinearEquiv.coe_inv, LinearEquiv.symm_apply_apply]
          abel
        rw [h3]
        exact sub_mem hw (hFsucc j h2)
    rw [← hFr]
    exact ⟨pres r le_rfl, presinv r le_rfl⟩
  have inPerp : ∀ t : V ≃ₗ[E] V, (∀ w ∈ H.perp (H.X Fr.f), t w - w ∈ H.X Fr.f) → ∀ w ∈ H.perp (H.X Fr.f), t w ∈ H.perp (H.X Fr.f) := by
    intro t ht w hw
    have h1 := (H.perp (H.X Fr.f)).add_mem hw (hXp _ (ht w hw))
    simpa using h1
  have hQ : ∀ t ∈ Fr.N, IsUnitary H t ∧ (∀ y ∈ H.X Fr.f, t y ∈ H.X Fr.f) ∧ (∀ y ∈ H.X Fr.f, t⁻¹ y ∈ H.X Fr.f) ∧
      (∀ w ∈ H.perp (H.X Fr.f), t w - w ∈ H.X Fr.f) ∧ (∀ w ∈ H.perp (H.X Fr.f), t⁻¹ w - w ∈ H.X Fr.f) := by
    intro t ht
    induction ht using Subgroup.closure_induction with
    | mem g hg =>
      obtain ⟨hgX, hgXi⟩ := gen g hg
      obtain ⟨hgu, _, hgP⟩ := hg
      refine ⟨hgu, hgX, hgXi, hgP, fun w hw => ?_⟩
      have hu : g⁻¹ w ∈ H.perp (H.X Fr.f) := by
        intro y hy
        rw [← hgu (g⁻¹ w) y, LinearEquiv.coe_inv, LinearEquiv.apply_symm_apply]
        exact hw _ (hgX y hy)
      have h1 := hgP _ hu
      rw [LinearEquiv.coe_inv, LinearEquiv.apply_symm_apply] at h1
      rw [LinearEquiv.coe_inv]
      have h2 := (H.X Fr.f).neg_mem h1
      simpa using h2
    | one => exact ⟨fun x y => rfl, fun y hy => hy, fun y hy => by simpa using hy, fun w _ => by simp,
        fun w _ => by simp⟩
    | mul x y _ _ hx hy =>
      refine ⟨fun u v => ?_, fun z hz => ?_, fun z hz => ?_, fun w hw => ?_, fun w hw => ?_⟩
      · rw [LinearEquiv.mul_apply, LinearEquiv.mul_apply, hx.1, hy.1]
      · rw [LinearEquiv.mul_apply]
        exact hx.2.1 _ (hy.2.1 z hz)
      · rw [mul_inv_rev, LinearEquiv.mul_apply]
        exact hy.2.2.1 _ (hx.2.2.1 z hz)
      · rw [LinearEquiv.mul_apply]
        have h1 := hx.2.2.2.1 (y w) (inPerp y hy.2.2.2.1 w hw)
        have h2 := hy.2.2.2.1 w hw
        have h3 := (H.X Fr.f).add_mem h1 h2
        simpa using h3
      · rw [mul_inv_rev, LinearEquiv.mul_apply]
        have hxw : x⁻¹ w ∈ H.perp (H.X Fr.f) := inPerp x⁻¹ hx.2.2.2.2 w hw
        have h1 := hy.2.2.2.2 (x⁻¹ w) hxw
        have h2 := hx.2.2.2.2 w hw
        have h3 := (H.X Fr.f).add_mem h1 h2
        simpa using h3
    | inv x _ hx =>
      refine ⟨fun u v => ?_, hx.2.2.1, by simpa using hx.2.1, hx.2.2.2.2, by simpa using hx.2.2.2.1⟩
      rw [LinearEquiv.coe_inv, ← hx.1 (x.symm u) (x.symm v), LinearEquiv.apply_symm_apply,
        LinearEquiv.apply_symm_apply]
  obtain ⟨_, _, _, hsP, _⟩ := hQ s hs
  exact ⟨inPerp s hsP v hv, hsP v hv⟩
end Formalism.L2.SG.GoodFamilyMass
