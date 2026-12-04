-- Prove2me | solution 1 for PositivityTheory.CW.PageTheorem.exists_lim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:56:39.750984+00:00
-- url     : https://prove2.me/submissions/f56d162c-80bb-4acf-8643-1eaac18e59b6

import Definitions.hex_8d.hex_31.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_SmoothSeminormAndSobolevBounds
import Definitions.hex_d2.hex_45.Def_Development_WeilBound_CoreStatements_PublishedTheorems_CasselmanWallach_PageTheorem
import Theorems.hex_16.hex_e8.Thm_PositivityTheory_CW_PageTheorem_sob_comm
import Theorems.hex_31.hex_5e.Thm_PositivityTheory_CW_PageTheorem_sob_tri
import Theorems.hex_e0.hex_92.Thm_PositivityTheory_CW_PageTheorem_sob_le_flatMap
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_9e.hex_06.Thm_GlobalTheory_SmoothGlob_stdOp_apply
import Theorems.hex_6e.hex_ff.Thm_GlobalTheory_TypeSum_sm_iff
import Theorems.hex_70.hex_0e.Thm_GlobalTheory_TypeSum_sobNorm_nonneg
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.SmoothGlob.stdOp_apply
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
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.LowTypeDetermined Filter Topology
open PositivityTheory PositivityTheory.CW PositivityTheory.CW.PageTheorem
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Mx n → (H →L[ℂ] H)}
variable {E : Type} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [IsUniformAddGroup E] [CompleteSpace E]
  [T2Space E] {p : ℕ → Seminorm ℂ E}
namespace PositivityTheory.CW.PageTheorem
theorem _root_.solution (hσ : IsURepOn (UJset ε) σ) (hp : WithSeminorms p) (hD : Dens ε σ) (T₀ : H →ₗ[ℂ] E)
    (S : ℕ → List (List (Mx n))) (C : ℕ → ℝ) (hS : ∀ i, Words (lieSet ε) (S i))
    (hC : ∀ i v, IsKFin ε σ v → p i (T₀ v) ≤ C i * sobNorm σ (S i) v) (w : H) (hw : Sm ε σ w) :
    ∃ x : E, ∀ i v, IsKFin ε σ v → p i (x - T₀ v) ≤ |C i| * sobNorm σ (S i) (w - v) := by
  have hsm : ∀ v, IsKFin ε σ v → Sm ε σ v := hD.1
  have hsub : ∀ a b : H, Sm ε σ a → Sm ε σ b → Sm ε σ (a - b) := fun a b ha hb =>
    sm_iff.2 ((smooth (Jm ε) σ).sub_mem (sm_iff.1 ha) (sm_iff.1 hb))
  have est : ∀ i a b, IsKFin ε σ a → IsKFin ε σ b →
      p i (T₀ a - T₀ b) ≤ |C i| * (sobNorm σ (S i) (w - a) + sobNorm σ (S i) (w - b)) := by
    intro i a b ha hb
    rw [← map_sub]
    refine ((hC i _ ((kfin ε σ).sub_mem ha hb)).trans
      (mul_le_mul_of_nonneg_right (le_abs_self _) (sobNorm_nonneg _ _ _))).trans
      (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    have := sob_tri hσ (S i) (hS i) (hsm a ha) hw (hsm b hb)
    rwa [sob_comm hσ (S i) (hS i) (hsm a ha) hw] at this
  let SS : ℕ → List (List (Mx n)) := fun k => (List.range (k + 1)).flatMap S
  have hSS : ∀ k, Words (lieSet ε) (SS k) := fun k l hl X hX => by
    obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 hl
    exact hS j l hj X hX
  choose v hv hvw using fun k : ℕ => hD.2.2 w hw (SS k) (hSS k) (1 / ((k : ℝ) + 1)) (by positivity)
  have hcl : ∀ i k, i ≤ k → sobNorm σ (S i) (w - v k) < 1 / ((k : ℝ) + 1) := fun i k hik =>
    (sob_le_flatMap S (w - v k) hik).trans_lt (hvw k)
  have hcau : CauchySeq fun k => T₀ (v k) := by
    rw [cauchySeq_iff_tendsto, uniformity_eq_comap_nhds_zero E, tendsto_comap_iff, hp.tendsto_nhds _ 0]
    intro i δ hδ
    obtain ⟨K, hK⟩ := exists_nat_gt (2 * (|C i| + 1) / δ)
    have small : ∀ k : ℕ, K ≤ k → 1 / ((k : ℝ) + 1) < δ / (2 * (|C i| + 1)) := by
      intro k hk
      have hk' : (K : ℝ) ≤ k := by exact_mod_cast hk
      have h1 := (div_lt_iff₀ hδ).1 hK
      have h2 := mul_le_mul_of_nonneg_right (by linarith : (K : ℝ) ≤ k + 1) hδ.le
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    rw [Filter.eventually_atTop]
    refine ⟨(max i K, max i K), fun q hq => ?_⟩
    have hq1 : max i K ≤ q.1 := hq.1
    have hq2 : max i K ≤ q.2 := hq.2
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, sub_zero]
    have e1 := (hcl i q.1 (le_of_max_le_left hq1)).trans (small q.1 (le_of_max_le_right hq1))
    have e2 := (hcl i q.2 (le_of_max_le_left hq2)).trans (small q.2 (le_of_max_le_right hq2))
    have h3 := est i (v q.2) (v q.1) (hv _) (hv _)
    have a0 := sobNorm_nonneg σ (S i) (w - v q.1)
    have b0 := sobNorm_nonneg σ (S i) (w - v q.2)
    have hA := abs_nonneg (C i)
    have hηd : 2 * (|C i| + 1) * (δ / (2 * (|C i| + 1))) = δ := by field_simp
    refine h3.trans_lt ?_
    nlinarith
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hcau
  refine ⟨x, fun i v' hv' => ?_⟩
  have hlim : Tendsto (fun k => p i (T₀ (v k) - T₀ v')) atTop (𝓝 (p i (x - T₀ v'))) :=
    ((hp.continuous_seminorm i).tendsto _).comp (hx.sub_const _)
  have hg : Tendsto (fun k : ℕ => |C i| * (1 / ((k : ℝ) + 1) + sobNorm σ (S i) (w - v')))
      atTop (𝓝 (|C i| * (0 + sobNorm σ (S i) (w - v')))) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.add_const _).const_mul _
  have := le_of_tendsto_of_tendsto hlim hg (Filter.eventually_atTop.2 ⟨i, fun k hk => (est i (v k) v' (hv k) hv').trans
    (mul_le_mul_of_nonneg_left (by linarith [(hcl i k hk).le]) (abs_nonneg _))⟩)
  simpa using this
end PositivityTheory.CW.PageTheorem
