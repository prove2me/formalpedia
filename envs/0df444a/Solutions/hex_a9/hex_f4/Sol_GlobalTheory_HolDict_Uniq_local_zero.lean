-- Prove2me | solution 1 for GlobalTheory.HolDict.Uniq.local_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T19:06:46.943333+00:00
-- url     : https://prove2.me/submissions/ccae48a8-5129-4797-b3ab-7603137003f3

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_f9.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothGramSchmidtIndefiniteHermitianFrames
import Definitions.hex_48.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegativeFrameDomainProductOpenPreconnectedStable
import Definitions.hex_6d.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusLawOfKilled
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_3d.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicTypeEqZeroOfTorusLawAtOne
import Theorems.hex_76.hex_d8.Thm_GlobalTheory_HolDict_Uniq_map_luMap
import Theorems.hex_f8.hex_89.Thm_GlobalTheory_HolDict_Uniq_norm_loP_le
import Theorems.hex_27.hex_58.Thm_GlobalTheory_HolDict_Uniq_differentiable_loP
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c3.hex_20.Thm_Formalism_L2_DIV_Inst_norm_one
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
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
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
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
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.Uniq
open Filter Topology
variable {n : ℕ} {ι : Type} [Fintype ι]
namespace GlobalTheory.HolDict.Uniq
theorem _root_.solution {Q : (ι → Fin n → Fin n → ℂ) → ℂ} {Ω : Set (ι → Fin n → Fin n → ℂ)} (hΩ : Ω ∈ 𝓝 (oneE ι n))
    (hQ : DifferentiableOn ℂ Q Ω)
    (hb : ∀ y ∈ Ω, ∀ b : ι → Mt n, (∀ τ, UpT (b τ)) → Q y = 0 → Q (fun τ => (Matrix.of (y τ) * b τ : Mt n)) = 0)
    (hd : ∀ y ∈ Ω, ∀ y' ∈ Ω, ∀ s : ι → Fin n → ℝ,
      (∀ τ, Matrix.of (y' τ) * diagonal (fun a => Complex.exp ((s τ a : ℂ) * Complex.I)) =
        diagonal (fun a => Complex.exp ((s τ a : ℂ) * Complex.I)) * Matrix.of (y τ)) → Q y' = Q y)
    (h1 : Q (oneE ι n) = 0) : Q =ᶠ[𝓝 (oneE ι n)] 0 := by
  obtain ⟨r, hr, hrΩ⟩ := Metric.mem_nhds_iff.1 hΩ
  have hmem : ∀ z : ι → Fin n → Fin n → ℂ, ‖z‖ < r → ∀ ζ : ℂ, ‖ζ‖ ≤ 1 →
      oneE ι n + loP ζ z ∈ Metric.ball (oneE ι n) r := by
    intro z hz ζ hζ
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact (norm_loP_le hζ z).trans_lt hz
  have hdisc : ∀ z : ι → Fin n → Fin n → ℂ, ‖z‖ < r → Q (oneE ι n + loP 1 z) = 0 := by
    intro z hz
    have hgd : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → DifferentiableAt ℂ (fun ζ : ℂ => Q (oneE ι n + loP ζ z)) ζ := by
      intro ζ hζ
      have hQa : DifferentiableAt ℂ Q (oneE ι n + loP ζ z) :=
        (hQ _ (hrΩ (hmem z hz ζ hζ))).differentiableAt
          (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds (hmem z hz ζ hζ)) hrΩ)
      exact hQa.comp ζ ((differentiable_loP z) ζ)
    have he : ∀ (θ : ℝ) (k : Fin n), Complex.exp ((((k : ℕ) : ℝ) * θ : ℝ) * Complex.I) =
        Complex.exp (θ * Complex.I) ^ (k : ℕ) := by
      intro θ k
      rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hcirc : ∀ ζ : ℂ, ‖ζ‖ = 1 → Q (oneE ι n + loP ζ z) = Q (oneE ι n + loP 1 z) := by
      intro ζ hζ
      have hζe : Complex.exp ((Complex.arg ζ : ℂ) * Complex.I) = ζ := by
        have := Complex.norm_mul_exp_arg_mul_I ζ
        rw [hζ] at this; simpa using this
      refine hd _ (hrΩ (hmem z hz 1 (by simp))) _ (hrΩ (hmem z hz ζ hζ.le))
        (fun _ a => ((a : ℕ) : ℝ) * Complex.arg ζ) ?_
      intro τ
      ext a c
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.of_apply, Pi.add_apply]
      simp only [he, hζe]
      simp only [oneE, loP]
      rcases lt_trichotomy c a with h | h | h
      · have hne : a ≠ c := (ne_of_lt h).symm
        have hca : (c : ℕ) ≤ a := (Fin.lt_iff_val_lt_val.mp h).le
        simp only [if_neg hne, if_pos h, zero_add, one_pow, one_mul]
        rw [show ζ ^ (a : ℕ) = ζ ^ ((a : ℕ) - c) * ζ ^ (c : ℕ) by
          rw [← pow_add, Nat.sub_add_cancel hca]]
        ring
      · subst h; simp [mul_comm]
      · have hne : a ≠ c := ne_of_lt h
        simp [hne, not_lt.2 h.le]
    have hmax := Complex.norm_le_of_forall_mem_frontier_norm_le (U := Metric.ball (0 : ℂ) 1)
      (f := fun ζ : ℂ => Q (oneE ι n + loP ζ z) - Q (oneE ι n + loP 1 z)) Metric.isBounded_ball
      (DifferentiableOn.diffContOnCl fun ζ hζ => by
        rw [closure_ball (0 : ℂ) one_ne_zero, mem_closedBall_zero_iff] at hζ
        exact ((hgd ζ hζ).sub_const _).differentiableWithinAt)
      (C := 0) (fun ζ hζ => by
        rw [frontier_ball (0 : ℂ) one_ne_zero, mem_sphere_zero_iff_norm] at hζ
        simp [hcirc ζ hζ])
      (subset_closure (Metric.mem_ball_self one_pos))
    have hl0 : loP (0 : ℂ) z = 0 := by
      funext τ a c
      simp only [loP, Pi.zero_apply]
      split_ifs with h
      · rw [zero_pow (Nat.sub_ne_zero_of_lt (Fin.lt_iff_val_lt_val.mp h)), zero_mul]
      · rfl
    have : Q (oneE ι n + loP 1 z) = Q (oneE ι n + loP 0 z) := by
      have h0 := norm_le_zero_iff.1 hmax
      simp only [sub_eq_zero] at h0
      exact h0.symm
    rw [this, hl0, add_zero, h1]
  have hS : Metric.ball (0 : ι → Fin n → Fin n → ℂ) (min r 1) ∈ 𝓝 (0 : ι → Fin n → Fin n → ℂ) :=
    Metric.ball_mem_nhds _ (lt_min hr one_pos)
  have himg : luMap '' Metric.ball (0 : ι → Fin n → Fin n → ℂ) (min r 1) ∈ 𝓝 (oneE ι n) := by
    rw [← map_luMap]; exact Filter.image_mem_map hS
  filter_upwards [himg] with y hy
  obtain ⟨z, hz, rfl⟩ := hy
  rw [mem_ball_zero_iff] at hz
  have hzr : ‖z‖ < r := hz.trans_le (min_le_left _ _)
  have hyΩ : oneE ι n + loP 1 z ∈ Ω := hrΩ (hmem z hzr 1 (by simp))
  have hup : ∀ τ, UpT (Matrix.of ((oneE ι n + upperParabolic z) τ) : Mt n) := by
    intro τ
    have hlow : ∀ a c : Fin n, c < a → (Matrix.of ((oneE ι n + upperParabolic z) τ) : Mt n) a c = 0 := by
      intro a c h
      simp [oneE, upperParabolic, h, (ne_of_lt h).symm]
    refine ⟨?_, hlow⟩
    rw [Matrix.det_of_upperTriangular (by intro a c h; exact hlow a c h)]
    refine Finset.prod_ne_zero_iff.2 fun a _ => ?_
    have hv : (Matrix.of ((oneE ι n + upperParabolic z) τ) : Mt n) a a = 1 + z τ a a := by simp [oneE, upperParabolic]
    rw [hv]
    intro h0
    have hm1 : z τ a a = -1 := by linear_combination h0
    have hle : ‖z τ a a‖ ≤ ‖z‖ :=
      ((norm_le_pi_norm (z τ a) a).trans (norm_le_pi_norm (z τ) a)).trans (norm_le_pi_norm z τ)
    rw [hm1, norm_neg, norm_one] at hle
    linarith [hz.trans_le (min_le_right r 1)]
  show Q (luMap z) = 0
  exact hb _ hyΩ _ hup (hdisc z hzr)
end GlobalTheory.HolDict.Uniq
