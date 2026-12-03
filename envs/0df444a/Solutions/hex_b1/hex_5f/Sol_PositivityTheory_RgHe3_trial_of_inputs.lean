-- Prove2me | solution 1 for PositivityTheory.RgHe3.trial_of_inputs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T22:25:45.496343+00:00
-- url     : https://prove2.me/submissions/eb1dce03-f1a9-472d-9178-fb1a3d2eed36

import Definitions.hex_fb.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Restrict
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_c5.hex_17.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_NormDifferenceBounds_TrialOfInputs
import Theorems.hex_33.hex_86.Thm_PositivityTheory_RgHe3_trialData_sum_emb_le
import Theorems.hex_49.hex_2b.Thm_PositivityTheory_RgHe3_trialData_term_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1d.hex_d7.Thm_ReciprocityTheory_ChartRestriction_DS_isDerivedOn_smE
import Theorems.hex_2b.hex_6a.Thm_ReciprocityTheory_ChartRestriction_DS_isInfUnitary_of_isDerivedOn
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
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
open Finset Matrix
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS PositivityTheory.UnitaryDecomposition PositivityTheory.RgHe
open trialData
namespace PositivityTheory.RgHe3
theorem _root_.solution : DSData → Mom2 → Approx → Restrict → Trial := by
  intro hDS hMom hApp hRes
  unfold DSData ForRep at hDS
  unfold Approx ForAlg at hApp
  unfold Mom2 at hMom
  unfold Restrict at hRes
  unfold Trial
  intro n ε ε' e lam d d' g hFits hOver
  obtain ⟨C0, hC0, hM⟩ := hMom n ε e lam d d' g hOver
  refine ⟨8 * C0 + 8, by linarith, ?_⟩
  intro t ht hHC hGap H _ _ _ π hIsDS
  have hU : IsURepOn (UJset ε) π := hIsDS.2.2.1
  obtain ⟨hU', I, hIc, hIE⟩ := hRes n ε ε' e H π hFits hU
  have key : ∀ N : ℝ, 1 ≤ N → N ^ 3 + 2 * N + 1 < 200 * N ^ 3 := by
    intro N h1
    have h2 : 1 ≤ N ^ 2 := by nlinarith
    have h3 : N ≤ N ^ 3 := by nlinarith
    nlinarith
  have hgap : ((n + 1 : ℕ) : ℝ) ^ 3 + 2 * ((n + 1 : ℕ) : ℝ) + 1 < 200 * ((n : ℝ) + 1) ^ 3 := by
    push_cast
    exact key _ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  obtain ⟨hcas, ⟨v, hv1, hvK⟩, hdense⟩ :=
    hDS (n + 1) ε H π hU (lam + t • d) (200 * ((n : ℝ) + 1) ^ 3) hHC hGap hgap hIsDS
  obtain ⟨η, hη1, hηb⟩ := hM t ht H π hU v hv1 hvK (hcas v)
  have hDer := isDerivedOn_smE hU
  have hG := hDer.glRep
  have hUn := isInfUnitary_of_isDerivedOn hU hDer
  obtain ⟨K, hKdef⟩ : ∃ K, ‖(2 : ℂ) • casimirK ε (smE ε π) η - ((casVal (lam + t • d) : ℝ) : ℂ) • η‖ = K :=
    ⟨_, rfl⟩
  have hK0 : 0 ≤ K := hKdef ▸ norm_nonneg _
  obtain ⟨S, hSdef⟩ : ∃ S, ∑ a : Fin n, ∑ b : Fin n,
      ‖(if a = b then ((t * d' a : ℝ) : ℂ) else 0)‖ ^ 2 = S := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hSdef ▸ sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have ht0 : 0 < t := by linarith
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, min (1 / 2 : ℝ) (min (t / (4 * K + 1)) (t / (4 * S + 1))) = δ :=
    ⟨_, rfl⟩
  have hδpos : 0 < δ := hδdef ▸ lt_min (by norm_num)
    (lt_min (div_pos ht0 (by linarith)) (div_pos ht0 (by linarith)))
  have hδ1 : δ ≤ 1 / 2 := hδdef ▸ min_le_left _ _
  have hδK : δ ≤ t / (4 * K + 1) := hδdef ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hδS : δ ≤ t / (4 * S + 1) := hδdef ▸ (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨f, ⟨F, hFfd, hFst, hfF⟩, hf⟩ := hdense (η : H) δ hδpos
  obtain ⟨η', hη'F, hdist, hsum⟩ :=
    hApp (n + 1) ε (smD ε π) (smE ε π) hG hUn (casVal (lam + t • d)) hcas F hFfd hFst η f hfF
  obtain ⟨w, rfl⟩ : ∃ w, η' = η - w := ⟨η - η', (sub_sub_cancel η η').symm⟩
  rw [sub_sub_cancel] at hdist hsum
  replace hsum : ∑ a, ∑ b, ‖smE ε π a b w‖ ^ 2 ≤ K * ‖η - f‖ :=
    hsum.trans_eq (by subst hKdef; rfl)
  have hηf : ‖η - f‖ < δ := hf
  have hw : ‖w‖ < δ := lt_of_le_of_lt hdist hηf
  have hKb : K * ‖η - f‖ ≤ t / 4 := by
    have h1 : K * ‖η - f‖ ≤ K * (t / (4 * K + 1)) :=
      mul_le_mul_of_nonneg_left (hηf.le.trans hδK) hK0
    have h2 : K * (t / (4 * K + 1)) ≤ t / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    linarith
  have hSb : S * ‖w‖ ^ 2 ≤ t / 4 := by
    have h0 := norm_nonneg w
    have e1 : ‖w‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ h0 hw.le 2
    have e2 : δ ^ 2 ≤ δ := by nlinarith
    have h1 : S * ‖w‖ ^ 2 ≤ S * (t / (4 * S + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) hS0
    have h2 : S * (t / (4 * S + 1)) ≤ t / 4 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    linarith
  have hI : ∀ z, ‖I z‖ = ‖z‖ := fun z => congrArg (‖·‖) (hIc z)
  have hn' : 1 / 2 ≤ ‖η - w‖ := by
    have := norm_sub_norm_le η (η - w)
    rw [sub_sub_cancel] at this
    linarith
  refine ⟨hU', ?_, I (η - w), ?_, ?_, ?_⟩
  · rw [Metric.dense_iff]
    intro y r hr
    obtain ⟨f2, -, hf2⟩ := hdense y r hr
    refine ⟨(I f2 : H), ?_, (I f2).2⟩
    rw [Metric.mem_ball, dist_comm, dist_eq_norm, hIc]
    exact hf2
  · intro h0
    have := hI (η - w)
    rw [h0, norm_zero] at this
    linarith
  · refine ⟨F.map I, by haveI := hFfd; infer_instance, ?_, Submodule.mem_map_of_mem hη'F⟩
    intro a b hab y hy
    obtain ⟨z, hz, rfl⟩ := Submodule.mem_map.mp hy
    rw [← hIE a b z]
    exact Submodule.mem_map_of_mem (hFst _ _ (by rw [hFits.2 a, hFits.2 b]; exact hab) z hz)
  · unfold qf
    simp only [Pi.smul_apply, smul_eq_mul]
    have hB := sum_emb_le (fun a => e (Sum.inl a)) (e.injective.comp Sum.inl_injective)
      (fun a b => ‖smE ε π a b w‖ ^ 2) (fun _ _ => sq_nonneg _)
    have hT : ∑ a : Fin n, ∑ b : Fin n, ‖smE ε' (res e π) a b (I (η - w)) -
        (if a = b then ((t * d' a : ℝ) : ℂ) else 0) • I (η - w)‖ ^ 2 ≤
        ∑ a : Fin n, ∑ b : Fin n,
          (2 * ‖smE ε π (e (Sum.inl a)) (e (Sum.inl b)) η -
              (if a = b then ((t * d' a : ℝ) : ℂ) else 0) • η‖ ^ 2 +
            4 * ‖smE ε π (e (Sum.inl a)) (e (Sum.inl b)) w‖ ^ 2 +
            4 * (‖(if a = b then ((t * d' a : ℝ) : ℂ) else 0)‖ ^ 2 * ‖w‖ ^ 2)) :=
      sum_le_sum fun a _ => sum_le_sum fun b _ => term_le I hI _ _ (hIE a b) _ η w
    have hsplit : ∑ a : Fin n, ∑ b : Fin n,
          (2 * ‖smE ε π (e (Sum.inl a)) (e (Sum.inl b)) η -
              (if a = b then ((t * d' a : ℝ) : ℂ) else 0) • η‖ ^ 2 +
            4 * ‖smE ε π (e (Sum.inl a)) (e (Sum.inl b)) w‖ ^ 2 +
            4 * (‖(if a = b then ((t * d' a : ℝ) : ℂ) else 0)‖ ^ 2 * ‖w‖ ^ 2)) =
        2 * ∑ a : Fin n, ∑ b : Fin n, ‖smE ε π (e (Sum.inl a)) (e (Sum.inl b)) η -
              (if a = b then ((t * d' a : ℝ) : ℂ) else 0) • η‖ ^ 2 +
          4 * ∑ a : Fin n, ∑ b : Fin n, ‖smE ε π (e (Sum.inl a)) (e (Sum.inl b)) w‖ ^ 2 +
          4 * ((∑ a : Fin n, ∑ b : Fin n,
            ‖(if a = b then ((t * d' a : ℝ) : ℂ) else 0)‖ ^ 2) * ‖w‖ ^ 2) := by
      simp only [sum_add_distrib, mul_sum, sum_mul]
    rw [hsplit, hSdef] at hT
    have hx2 : 1 / 4 ≤ ‖I (η - w)‖ ^ 2 := by
      rw [hI]
      nlinarith
    have hfin := mul_le_mul_of_nonneg_left hx2 (by positivity : (0 : ℝ) ≤ (8 * C0 + 8) * t)
    linarith
end PositivityTheory.RgHe3
