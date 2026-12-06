-- Prove2me | solution 1 for GlobalTheory.Shares.Low.forms_not_small
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:26:32.811939+00:00
-- url     : https://prove2.me/submissions/a09d0736-6ce5-4e9e-b82d-28b3f963c4d2

import Mathlib
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_bd.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LocalUnfoldBStatementHolds
import Definitions.hex_0c.hex_b2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_CuspidalExponentialDecay
import Definitions.hex_bd.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoWeightStatementPfA
import Definitions.hex_cb.hex_74.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DomSubsetClosureIsGenFrame
import Definitions.hex_83.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsCoordsNoHomogeneousRelationGenericHyperpla
import Definitions.hex_fa.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaFormsNotSmallWhereCombinationsVanish
import Theorems.hex_16.hex_87.Thm_P2M_GlobalTheory_Shares_Low_eval__smul_of_isHomogeneous_b712864fd8a5
import Theorems.hex_9b.hex_d8.Thm_P2M_GlobalTheory_Shares_Low_eval__cons_zero_590a2050bc86
import Theorems.hex_a4.hex_51.Thm_P2M_GlobalTheory_Shares_Low_continuous_eval__d367e2957849
import Theorems.hex_53.hex_a4.Thm_GlobalTheory_Shares_Low_isHomogeneous_expand
import Theorems.hex_77.hex_f5.Thm_P2M_GlobalTheory_Shares_Low_eval__expand__1bfc61ec9e8e
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_Shares_Low_decay_le
import Theorems.hex_70.hex_6e.Thm_GlobalTheory_Shares_Low_exists_rel
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5a.hex_de.Thm_GlobalTheory_exists_coordinates_no_homogeneous_relation_of_generic_zero
import Theorems.hex_39.hex_82.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_V_zero_app
import Theorems.hex_e4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_add
import Theorems.hex_42.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_cc
import Theorems.hex_fd.hex_07.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_eq_zero
import Theorems.hex_6f.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_intCast
import Theorems.hex_cb.hex_3e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_inv
import Theorems.hex_6c.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_mul
import Theorems.hex_88.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_natCast
import Theorems.hex_b2.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_neg
import Theorems.hex_dd.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_one
import Theorems.hex_c7.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_sub
import Theorems.hex_1d.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_cc_zero
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_83.hex_67.Thm_ReciprocityTheory_L2DbarEstimates_CkR_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_8a.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mul
import Theorems.hex_23.hex_0f.Thm_ReciprocityTheory_L2DbarEstimates_Holo_mul
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_d7.hex_58.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_mul
import Theorems.hex_cd.hex_c7.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_mul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_fb.hex_c8.Thm_ReciprocityTheory_L2DbarEstimates_Y_fn_hom_zero
import Theorems.hex_f8.hex_c2.Thm_ReciprocityTheory_L2DbarEstimates_norm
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
attribute [local simp] ReciprocityTheory.ChartRestriction.G.AR.Up.IW.V_zero_app
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_add
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_cc
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_eq_zero
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_intCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_inv
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_mul
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_natCast
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_neg
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_one
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_sub
attribute [local simp] ReciprocityTheory.ChartRestriction.G.FD.HermitianTraceFormVanishing.cc_zero
attribute [local simp] ReciprocityTheory.L2DbarEstimates.Y.fn_hom_zero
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
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates MeasureTheory Topology GlobalTheory.Shares
open scoped ContDiff ENNReal Matrix
open GlobalTheory GlobalTheory.Shares GlobalTheory.Shares.Low
open MvPolynomial Filter
namespace GlobalTheory.Shares.Low
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r) (Xa : ArchInM X) (K : Type) [Field K] (σ : K →+* ℂ) (t : Fin (nd X + 1) × Fin Xa.N → ℂ), (∀ Q : MvPolynomial (Fin (nd X + 1) × Fin Xa.N) K, Q ≠ 0 → MvPolynomial.eval₂ σ t Q ≠ 0) → RelIn σ X Xa → let sf : Fin (nd X + 1) → Frame X.Ψ r → ℂ := fun i x => ∑ j, t (i, j) * Xa.w j x; ∃ ε c0 : ℝ, 0 < ε ∧ 0 < c0 ∧ ∀ x ∈ X.dom, ∑ i : Fin (nd X), ‖sf i.succ x‖ ^ 2 < ε * ‖sf 0 x‖ ^ 2 → c0 ≤ ∑ k, X.pnorm Xa.L (Xa.w k) x ^ 2 := by
  intro E _ _ _ r X Xa K _ σ t ht hR sf
  by_contra hcon
  have hseq : ∀ n : ℕ, ∃ x ∈ X.dom, ∑ i : Fin (nd X), ‖sf i.succ x‖ ^ 2 < (1 / ((n : ℝ) + 1)) * ‖sf 0 x‖ ^ 2 ∧
      ∑ k, X.pnorm Xa.L (Xa.w k) x ^ 2 < 1 / ((n : ℝ) + 1) := by
    intro n
    by_contra h
    push Not at h
    exact hcon ⟨_, _, Nat.one_div_pos_of_nat (n := n), Nat.one_div_pos_of_nat (n := n), h⟩
  choose xs hxs hs hw using hseq
  set k := 2 * (Xa.i * (Xa.g0 / 2)) with hk
  have hk0 : 0 < k := by
    have h1 := Xa.i_pos
    have h2 := Xa.genus_pos
    obtain ⟨m, hm⟩ := Xa.genus_even
    have : 0 < Xa.g0 / 2 := by omega
    positivity
  set ρ : ℕ → ℝ := fun n => ‖fun j => Xa.w j (xs n)‖ with hρ
  have hρ0 : ∀ n, 0 < ρ n := fun n => by
    obtain ⟨j, hj⟩ := Xa.w_nz _ (hxs n)
    exact norm_pos_iff.mpr fun h => hj (congrFun h j)
  set u : ℕ → Fin Xa.N → ℂ := fun n j => ((ρ n : ℂ))⁻¹ * Xa.w j (xs n) with hu
  have hnρ : ∀ n, ‖((ρ n : ℂ))⁻¹‖ = (ρ n)⁻¹ := fun n => by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (hρ0 n).le]
  have hu1 : ∀ n, u n ∈ Metric.sphere (0 : Fin Xa.N → ℂ) 1 := fun n => by
    have : u n = ((ρ n : ℂ))⁻¹ • fun j => Xa.w j (xs n) := rfl
    rw [mem_sphere_zero_iff_norm, this, norm_smul, hnρ]
    exact inv_mul_cancel₀ (hρ0 n).ne'
  obtain ⟨ζ, hζ, φ, hφ, hlim⟩ := (isCompact_sphere (0 : Fin Xa.N → ℂ) 1).tendsto_subseq hu1
  have hζ0 : ζ ≠ 0 := by
    rintro rfl
    simp at hζ
  have hε : Tendsto (fun n : ℕ => 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hlin : ∀ i, Tendsto (fun n => ‖∑ j, t (i, j) * u (φ n) j‖ ^ 2) atTop (𝓝 (‖∑ j, t (i, j) * ζ j‖ ^ 2)) := fun i =>
    ((tendsto_finsetSum _ fun j _ => ((continuous_apply j).continuousAt.tendsto.comp hlim).const_mul _).norm).pow 2
  have hsu : ∀ i n, ‖∑ j, t (i, j) * u n j‖ ^ 2 = (ρ n)⁻¹ ^ 2 * ‖sf i (xs n)‖ ^ 2 := fun i n => by
    have : ∑ j, t (i, j) * u n j = ((ρ n : ℂ))⁻¹ * sf i (xs n) := by
      simp only [hu, sf, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this, norm_mul, hnρ, mul_pow]
  have hzero : ∀ i : Fin (nd X), ∑ j, t (i.succ, j) * ζ j = 0 := fun i => by
    have h1 := le_of_tendsto_of_tendsto' (hlin i.succ) (hε.mul (hlin 0)) (fun n => by
      rw [hsu, hsu, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact (Finset.single_le_sum (f := fun i : Fin (nd X) => ‖sf i.succ (xs (φ n))‖ ^ 2)
        (fun _ _ => by positivity) (Finset.mem_univ i)).trans (hs (φ n)).le)
    rw [zero_mul] at h1
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h1 (by positivity)))
  obtain ⟨jj, hjj⟩ := GlobalTheory.exists_coordinates_no_homogeneous_relation_of_generic_zero K σ (nd X) Xa.N (fun p => t (p.1.succ, p.2)) ζ (fun Q hQ => by
    have hinj : Function.Injective (fun p : Fin (nd X) × Fin Xa.N => ((p.1.succ, p.2) : Fin (nd X + 1) × Fin Xa.N)) :=
      (Fin.succ_injective _).prodMap Function.injective_id
    have := ht (rename _ Q) (fun h => hQ (rename_injective _ hinj (by rw [h, map_zero])))
    rwa [eval₂_rename] at this) hζ0 hzero
  obtain ⟨Q, d, h0, hh, hv⟩ := exists_rel X Xa σ hR jj
  refine hjj (expand k ((finSuccEquiv K (nd X + 1) Q).coeff 0)) (k * d) ((expand_ne_zero hk0).mpr h0)
    (isHomogeneous_expand (hh.finSuccEquiv_coeff_isHomogeneous 0 d (zero_add d)) k) ?_
  rw [eval₂_expand', ← eval₂_cons_zero]
  obtain ⟨C, hC⟩ := decay_le X Xa
  set b : ℕ → ℂ := fun n => ((ρ n : ℂ))⁻¹ ^ k * (Xa.et (xs n) * Xa.th1 (xs n) ^ (Xa.i * (Xa.g0 / 2))) with hb
  have hb0 : Tendsto (fun n => b (φ n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ‖b (φ n)‖ ^ 2) atTop (𝓝 0) := by
      have h2 := hε.const_mul |C|
      rw [mul_zero] at h2
      refine squeeze_zero (fun n => by positivity) (fun n => ?_) h2
      have h3 := hC _ (hxs (φ n))
      have h4 : C * (∑ k, X.pnorm Xa.L (Xa.w k) (xs (φ n)) ^ 2) ≤ |C| * (1 / ((φ n : ℝ) + 1)) :=
        (mul_le_mul_of_nonneg_right (le_abs_self _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans
          (mul_le_mul_of_nonneg_left (hw (φ n)).le (abs_nonneg _))
      have h5 : 0 < (ρ (φ n) ^ k) ^ 2 := pow_pos (pow_pos (hρ0 _) _) _
      simp only [hb]
      rw [norm_mul, norm_pow, hnρ, mul_pow, inv_pow, inv_pow, inv_mul_le_iff₀' h5]
      exact h3.trans (mul_le_mul_of_nonneg_right h4 h5.le)
    have h2 := h1.sqrt
    simp only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] at h2
    exact tendsto_zero_iff_norm_tendsto_zero.mpr h2
  have hval : ∀ n, eval₂ σ (Fin.cons (b n) (fun a => u n (jj a) ^ k) : Fin (nd X + 2) → ℂ) Q = 0 := fun n => by
    have h1 := eval₂_smul_of_isHomogeneous σ hh (Fin.cons (Xa.et (xs n) * Xa.th1 (xs n) ^ (Xa.i * (Xa.g0 / 2)))
        (fun a => Xa.w (jj a) (xs n) ^ k) : Fin (nd X + 2) → ℂ) (((ρ n : ℂ))⁻¹ ^ k)
    rw [hv _ (hxs n), mul_zero] at h1
    convert h1 using 2
    funext i
    refine Fin.cases rfl (fun a => ?_) i
    simp only [Fin.cons_succ, hu, mul_pow]
  have hT : Tendsto (fun n => (Fin.cons (b (φ n)) (fun a => u (φ n) (jj a) ^ k) : Fin (nd X + 2) → ℂ)) atTop
      (𝓝 (Fin.cons 0 (fun a => ζ (jj a) ^ k) : Fin (nd X + 2) → ℂ)) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    refine Fin.cases hb0 (fun a => ?_) i
    exact ((continuous_apply (jj a)).continuousAt.tendsto.comp hlim).pow k
  have hfin := (continuous_eval₂ σ Q).continuousAt.tendsto.comp hT
  exact tendsto_nhds_unique hfin (tendsto_const_nhds.congr fun n => (hval (φ n)).symm)
end GlobalTheory.Shares.Low
