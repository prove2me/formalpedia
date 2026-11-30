-- Prove2me | solution 1 for GlobalTheory.MangoldtSeries.tendsto_of_partial_sums
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:46:38.512596+00:00
-- url     : https://prove2.me/submissions/c15a90dc-5a33-43ea-9c5b-cb202f53f0e7

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_14.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExplZeta_63546cc11c238c13
import Definitions.hex_3d.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExplChi_835b5c3e5944dd1c
import Definitions.hex_51.hex_30.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__LogDerOne_a1ce1da79bfc3842
import Definitions.hex_5d.hex_26.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ZeroCount_7adbd364936f9fe0
import Definitions.hex_56.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_Psi0ZeroFreeRegionBoundStatement
import Definitions.hex_22.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LogDerivSeriesOfExplicit
import Theorems.hex_72.hex_14.Thm_GlobalTheory_MangoldtSeries_abel
import Theorems.hex_2e.hex_0e.Thm_GlobalTheory_MangoldtSeries_rpow_diff_le
import Theorems.hex_40.hex_f2.Thm_GlobalTheory_MangoldtSeries_summable_inv_mul_log_sq
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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


section
open Finset ArithmeticFunction Filter Topology
noncomputable section
namespace GlobalTheory.MangoldtSeries
private lemma conv_eq_coeff_alg_mul (a : ℕ → ℂ) (s : ℝ) (n : ℕ) :
    a n / (n : ℂ) ^ (s : ℂ) = a n * ((((n : ℕ) : ℝ) ^ (-s) : ℝ) : ℂ) := by
  rw [Real.rpow_neg (Nat.cast_nonneg n), Complex.ofReal_inv,
    Complex.ofReal_cpow (Nat.cast_nonneg n), Complex.ofReal_natCast, div_eq_mul_inv]
private lemma sum_div_cpow_eq_abel_summation (a : ℕ → ℂ) (s : ℝ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, a n / (n : ℂ) ^ (s : ℂ) =
      (∑ n ∈ Icc 1 N, a n) * ((((N + 1 : ℕ) : ℝ) ^ (-s) : ℝ) : ℂ) +
      ∑ n ∈ range N, (∑ k ∈ Icc 1 (n + 1), a k) *
        (((((n + 1 : ℕ) : ℝ) ^ (-s) : ℝ) : ℂ) - ((((n + 2 : ℕ) : ℝ) ^ (-s) : ℝ) : ℂ)) := by
  rw [Finset.sum_congr rfl (fun n _ => conv_eq_coeff_alg_mul a s n)]
  exact abel a (fun m => ((((m : ℕ) : ℝ) ^ (-s) : ℝ) : ℂ)) N
private lemma sum_range_lseries_term_eq_sum_Icc_div_cpow (a : ℕ → ℂ) (s : ℂ) (N : ℕ) :
    ∑ n ∈ range (N + 1), LSeries.term a s n = ∑ n ∈ Icc 1 N, a n / (n : ℂ) ^ s := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (Nat.le_add_left 1 N),
      LSeries.term_of_ne_zero (Nat.succ_ne_zero N)]
private lemma tendsto_sum_Icc_mul_rpow_zero_of_bound_log_sq (a : ℕ → ℂ) (K : ℝ)
    (hA : ∀ N : ℕ, 2 ≤ N → ‖∑ n ∈ Icc 1 N, a n‖ ≤ K * N / Real.log N ^ 2) (s : ℝ) (hs : 1 ≤ s) :
    Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, a n) * ((((N + 1 : ℕ) : ℝ) ^ (-s) : ℝ) : ℂ))
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun N : ℕ => |K| / Real.log N ^ 2) atTop (𝓝 0) := by
    apply Tendsto.div_atTop tendsto_const_nhds
    exact (tendsto_pow_atTop two_ne_zero).comp
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [Filter.eventually_ge_atTop 2] with N hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hL : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hNne := hN0.ne'
  have hLne := hL.ne'
  have hp : 0 < (((N + 1 : ℕ) : ℝ) ^ (-s) : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  have hle : (((N + 1 : ℕ) : ℝ) ^ (-s) : ℝ) ≤ 1 / N := by
    calc (((N + 1 : ℕ) : ℝ) ^ (-s) : ℝ) ≤ ((N + 1 : ℕ) : ℝ) ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_cast; omega) (by linarith)
      _ = 1 / ((N + 1 : ℕ) : ℝ) := by rw [Real.rpow_neg_one, one_div]
      _ ≤ 1 / N := by
          apply one_div_le_one_div_of_le hN0
          push_cast
          linarith
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
  have hAN : ‖∑ n ∈ Icc 1 N, a n‖ ≤ |K| * N / Real.log N ^ 2 :=
    (hA N hN).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self K) hN0.le) (sq_nonneg _))
  calc ‖∑ n ∈ Icc 1 N, a n‖ * (((N + 1 : ℕ) : ℝ) ^ (-s)) ≤
        (|K| * N / Real.log N ^ 2) * (1 / N) := mul_le_mul hAN hle hp.le (by positivity)
    _ = |K| / Real.log N ^ 2 := by field_simp
private lemma summable_indicator_add_inv_mul_log_sq (a : ℕ → ℂ) (K : ℝ) :
    Summable (fun n : ℕ => 2 * ‖a 1‖ * (if n = 0 then 1 else 0) +
      2 * |K| * (1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) ^ 2))) := by
  refine Summable.add ?_ ?_
  · exact ((hasSum_ite_eq 0 (1 : ℝ)).summable).mul_left _
  · exact ((summable_nat_add_iff 1).2 summable_inv_mul_log_sq).mul_left _
private lemma norm_sum_Icc_mul_rpow_sub_rpow_le (a : ℕ → ℂ) (K : ℝ)
    (hA : ∀ N : ℕ, 2 ≤ N → ‖∑ n ∈ Icc 1 N, a n‖ ≤ K * N / Real.log N ^ 2)
    (s : ℝ) (h1 : 1 ≤ s) (h2 : s ≤ 2) (n : ℕ) :
    ‖(∑ k ∈ Icc 1 (n + 1), a k) *
        (((((n + 1 : ℕ) : ℝ) ^ (-s) : ℝ) : ℂ) - ((((n + 2 : ℕ) : ℝ) ^ (-s) : ℝ) : ℂ))‖ ≤
      2 * ‖a 1‖ * (if n = 0 then 1 else 0) +
        2 * |K| * (1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) ^ 2)) := by
  have hx1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by norm_cast; omega
  have hx0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by linarith
  have hd := rpow_diff_le ((n + 1 : ℕ) : ℝ) s hx1 h1 h2
  have e2 : ((n + 2 : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
  rw [← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, e2]
  have hK0 : 0 ≤ 2 * |K| * (1 / (((n + 1 : ℕ) : ℝ) * Real.log ((n + 1 : ℕ) : ℝ) ^ 2)) :=
    mul_nonneg (by positivity) (one_div_nonneg.2 (mul_nonneg hx0.le (sq_nonneg _)))
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hA1 : ∑ k ∈ Icc 1 (0 + 1), a k = a 1 := by simp
    rw [hA1, if_pos rfl]
    have hd' : |((0 + 1 : ℕ) : ℝ) ^ (-s) - (((0 + 1 : ℕ) : ℝ) + 1) ^ (-s)| ≤ 2 := by
      calc _ ≤ 2 / ((0 + 1 : ℕ) : ℝ) ^ 2 := hd
        _ = 2 := by norm_num
    calc ‖a 1‖ * |((0 + 1 : ℕ) : ℝ) ^ (-s) - (((0 + 1 : ℕ) : ℝ) + 1) ^ (-s)| ≤ ‖a 1‖ * 2 :=
          mul_le_mul_of_nonneg_left hd' (norm_nonneg _)
      _ ≤ _ := by linarith
  · rw [if_neg (by omega), mul_zero, zero_add]
    have hL : 0 < Real.log ((n + 1 : ℕ) : ℝ) := Real.log_pos (by norm_cast; omega)
    have hxne := hx0.ne'
    have hLne := hL.ne'
    have hAn : ‖∑ k ∈ Icc 1 (n + 1), a k‖ ≤
        |K| * ((n + 1 : ℕ) : ℝ) / Real.log ((n + 1 : ℕ) : ℝ) ^ 2 :=
      (hA (n + 1) (by omega)).trans (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_abs_self K) hx0.le) (sq_nonneg _))
    calc _ ≤ (|K| * ((n + 1 : ℕ) : ℝ) / Real.log ((n + 1 : ℕ) : ℝ) ^ 2) *
          (2 / ((n + 1 : ℕ) : ℝ) ^ 2) := mul_le_mul hAn hd (abs_nonneg _) (by positivity)
      _ = _ := by field_simp
private lemma tendsto_mul_rpow_sub_rpow_nhdsGT_one (c : ℂ) (n : ℕ) :
    Tendsto (fun s : ℝ => c * (((((n + 1 : ℕ) : ℝ) ^ (-s) : ℝ) : ℂ) -
        ((((n + 2 : ℕ) : ℝ) ^ (-s) : ℝ) : ℂ))) (𝓝[>] 1)
      (𝓝 (c * (((((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)) : ℝ) : ℂ) -
        ((((n + 2 : ℕ) : ℝ) ^ (-(1 : ℝ)) : ℝ) : ℂ)))) := by
  apply Tendsto.mono_left _ nhdsWithin_le_nhds
  have h1 : Continuous (fun s : ℝ => (((n + 1 : ℕ) : ℝ) ^ (-s) : ℝ)) :=
    continuous_const.rpow continuous_neg (fun _ => Or.inl (by positivity))
  have h2 : Continuous (fun s : ℝ => (((n + 2 : ℕ) : ℝ) ^ (-s) : ℝ)) :=
    continuous_const.rpow continuous_neg (fun _ => Or.inl (by positivity))
  exact (continuous_const.mul ((Complex.continuous_ofReal.comp h1).sub
    (Complex.continuous_ofReal.comp h2))).tendsto 1
end GlobalTheory.MangoldtSeries
end
end

set_option autoImplicit false
open Finset ArithmeticFunction Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.MangoldtSeries
namespace GlobalTheory.MangoldtSeries
theorem _root_.solution (a : ℕ → ℂ) (K : ℝ) (G : ℝ → ℂ)
    (hA : ∀ N : ℕ, 2 ≤ N → ‖∑ n ∈ Icc 1 N, a n‖ ≤ K * N / Real.log N ^ 2)
    (hG : ContinuousAt G 1)
    (hL : ∀ s : ℝ, 1 < s → LSeriesHasSum a s (G s)) :
    Tendsto (fun N : ℕ => ∑ n ∈ Icc 1 N, a n / (n : ℂ)) atTop (𝓝 (G 1)) := by
  have hB := summable_indicator_add_inv_mul_log_sq a K
  have hg := norm_sum_Icc_mul_rpow_sub_rpow_le a K hA
  have hsum : ∀ s : ℝ, 1 ≤ s → s ≤ 2 →
      Tendsto (fun N : ℕ => ∑ n ∈ Icc 1 N, a n / (n : ℂ) ^ (s : ℂ)) atTop
        (𝓝 (∑' n : ℕ, (∑ k ∈ Icc 1 (n + 1), a k) *
          (((((n + 1 : ℕ) : ℝ) ^ (-s) : ℝ) : ℂ) - ((((n + 2 : ℕ) : ℝ) ^ (-s) : ℝ) : ℂ)))) := by
    intro s h1 h2
    have hS := (hB.of_norm_bounded (hg s h1 h2)).hasSum.tendsto_sum_nat
    have h := (tendsto_sum_Icc_mul_rpow_zero_of_bound_log_sq a K hA s h1).add hS
    rw [zero_add] at h
    refine h.congr (fun N => ?_)
    rw [sum_div_cpow_eq_abel_summation]
  have hF : Tendsto (fun s : ℝ => ∑' n : ℕ, (∑ k ∈ Icc 1 (n + 1), a k) *
        (((((n + 1 : ℕ) : ℝ) ^ (-s) : ℝ) : ℂ) - ((((n + 2 : ℕ) : ℝ) ^ (-s) : ℝ) : ℂ))) (𝓝[>] 1)
      (𝓝 (∑' n : ℕ, (∑ k ∈ Icc 1 (n + 1), a k) *
        (((((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)) : ℝ) : ℂ) -
          ((((n + 2 : ℕ) : ℝ) ^ (-(1 : ℝ)) : ℝ) : ℂ)))) := by
    refine tendsto_tsum_of_dominated_convergence hB (fun n => tendsto_mul_rpow_sub_rpow_nhdsGT_one _ n) ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))] with s hs1 hs2
    exact hg s (le_of_lt hs1) (le_of_lt hs2)
  have hGs : ∀ s : ℝ, 1 < s → s ≤ 2 → G s = ∑' n : ℕ, (∑ k ∈ Icc 1 (n + 1), a k) *
      (((((n + 1 : ℕ) : ℝ) ^ (-s) : ℝ) : ℂ) - ((((n + 2 : ℕ) : ℝ) ^ (-s) : ℝ) : ℂ)) := by
    intro s h1 h2
    have h1' : Tendsto (fun N : ℕ => ∑ n ∈ Icc 1 N, a n / (n : ℂ) ^ (s : ℂ)) atTop (𝓝 (G s)) := by
      have h := (HasSum.tendsto_sum_nat (hL s h1)).comp (tendsto_add_atTop_nat 1)
      refine h.congr (fun N => ?_)
      exact sum_range_lseries_term_eq_sum_Icc_div_cpow a s N
    exact tendsto_nhds_unique h1' (hsum s h1.le h2)
  have hG1 : G 1 = ∑' n : ℕ, (∑ k ∈ Icc 1 (n + 1), a k) *
      (((((n + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)) : ℝ) : ℂ) - ((((n + 2 : ℕ) : ℝ) ^ (-(1 : ℝ)) : ℝ) : ℂ)) := by
    have hGt : Tendsto G (𝓝[>] 1) (𝓝 (G 1)) := hG.tendsto.mono_left nhdsWithin_le_nhds
    have hev : G =ᶠ[𝓝[>] 1] (fun s : ℝ => ∑' n : ℕ, (∑ k ∈ Icc 1 (n + 1), a k) *
        (((((n + 1 : ℕ) : ℝ) ^ (-s) : ℝ) : ℂ) - ((((n + 2 : ℕ) : ℝ) ^ (-s) : ℝ) : ℂ))) := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))] with s hs1 hs2
      exact hGs s hs1 (le_of_lt hs2)
    exact tendsto_nhds_unique (hGt.congr' hev) hF
  rw [hG1]
  refine (hsum 1 le_rfl (by norm_num)).congr (fun N => Finset.sum_congr rfl (fun n _ => ?_))
  rw [Complex.ofReal_one, Complex.cpow_one]
end GlobalTheory.MangoldtSeries
