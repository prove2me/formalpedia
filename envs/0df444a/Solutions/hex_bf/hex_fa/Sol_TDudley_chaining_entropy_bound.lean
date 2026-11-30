-- Prove2me | solution 1 for TDudley.chaining_entropy_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:09:26.267574+00:00
-- url     : https://prove2.me/submissions/a8f2bd87-0009-4705-8754-f8bd11a56a0f

import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy
import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Cases
import Definitions.hex_8f.hex_89.Def_SLT_TDudley
import Theorems.hex_4a.hex_b8.Thm_TDudley_IsSubsetENet_exists_near
import Theorems.hex_48.hex_58.Thm_TDudley_integral_dudley_chain_bound
import Theorems.hex_4b.hex_a8.Thm_TDudley_subsetENetCard_antitoneOn_Ioc
import Theorems.hex_0b.hex_32.Thm_TDudley_exists_dudley_chain_consistent
import Theorems.hex_be.hex_26.Thm_TDudley_dudley_base_bound
import Theorems.hex_b1.hex_7d.Thm_TDudley_dudley_base_bound_integral
import Theorems.hex_cd.hex_cf.Thm_TDudley_dudley_step_bound_tight
import Theorems.hex_7b.hex_16.Thm_TDudley_dudley_sum_bound_tight
import Theorems.hex_20.hex_5c.Thm_TDudley_integrable_step_sup_of_subGaussian
import Theorems.hex_d6.hex_00.Thm_TDudley_integrable_pairwise_sup_of_subGaussian
import Theorems.hex_c9.hex_85.Thm_IsSubGaussianProcess_symm


set_option autoImplicit false
open scoped BigOperators
open scoped Real
open scoped Nat
open scoped Classical
open scoped Pointwise
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Metric Real Topology
variable {α : Type*} [PseudoMetricSpace α]
open TDudley
set_option maxHeartbeats 0
namespace TDudley
theorem _root_.solution
  {α : Type*} [PseudoMetricSpace α]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {T : Set α} {X : Ω → α → ℝ}
  {D : ℝ} (hD : 0 < D)
  (h_diam : ∀ x ∈ T, ∀ y ∈ T, dist x y ≤ D)
  (h_sg : ∀ x ∈ T, ∀ y ∈ T, IsSubGaussian (fun ω => X ω x - X ω y) (dist x y ^ 2) P)
  (h_finite_cov : ∀ ε > 0, ∃ u : Set α, u.Finite ∧ IsSubsetENet T u ε)
  (h_T_nonempty : T.Nonempty)
  {δ' : ℝ} (hδ' : 0 < δ') (hδ'D : δ' ≤ D / 4)
  {U : Set α} (hU_fin : U.Finite) (hU_subset : U ⊆ T) (hU_nonempty : U.Nonempty)
  (hU_ncard : U.ncard ≤ subsetENetCard T δ') :
  ∫ ω, (⨆ u ∈ U, ⨆ v ∈ U, |X ω u - X ω v|) ∂P ≤
    16 * dudleyEntropyIntegral T (δ' / 4) D := by
  
  by_cases hU_single : U.ncard ≤ 1
  · 
    have hU1 : U.ncard = 1 := Nat.le_antisymm hU_single
      (Set.ncard_pos hU_fin |>.mpr hU_nonempty)
    obtain ⟨u₀, hu₀_eq⟩ := Set.ncard_eq_one.mp hU1
    refine le_trans ?_ (mul_nonneg (by norm_num : (0:ℝ) ≤ 16) ?_)
    · rw [hu₀_eq]
      refine le_of_eq ?_
      rw [MeasureTheory.integral_eq_zero_of_ae]
      filter_upwards with ω
      apply le_antisymm _ (Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ =>
        Real.iSup_nonneg fun _ => Real.iSup_nonneg fun _ => abs_nonneg _)
      haveI : Nonempty α := ⟨u₀⟩
      apply ciSup_le; intro u
      rw [ciSup_eq_ite]; split_ifs with hu
      · rw [Set.mem_singleton_iff.mp hu]
        apply ciSup_le; intro v
        rw [ciSup_eq_ite]; split_ifs with hv
        · rw [Set.mem_singleton_iff.mp hv]; simp
        · simp
      · simp
    · exact MeasureTheory.setIntegral_nonneg measurableSet_Icc
        (fun x _ => Real.sqrt_nonneg _)
  
  push Not at hU_single
  
  set L := Nat.ceil (Real.logb 2 (D / δ')) with hL_def
  set eps : ℕ → ℝ := fun m => D * 2 ^ (-(m : ℝ)) with heps_def
  have h_eps_eq : ∀ m : ℕ, eps m = D * 2 ^ (-(m : ℝ)) := fun _ => rfl
  have h_eps_pos : ∀ m : ℕ, 0 < eps m := fun m => by simp [heps_def]; positivity
  
  have hL_ge_1 : 1 ≤ L := by
    rw [hL_def]; rw [Nat.one_le_ceil_iff]
    exact Real.logb_pos (by norm_num) (by rw [lt_div_iff₀ hδ']; linarith)
  have hL_ge_2 : 2 ≤ L := by
    suffices h : (2 : ℝ) ≤ ↑L by exact_mod_cast h
    have h4 : (4 : ℝ) ≤ D / δ' := by rw [le_div_iff₀ hδ']; linarith
    have h_logb : (2 : ℝ) ≤ Real.logb 2 (D / δ') := by
      rw [Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2) (div_pos hD hδ')]
      norm_num; exact h4
    linarith [Nat.le_ceil (Real.logb 2 (D / δ'))]
  
  have h_fc : ∀ m < L, ∃ u, u.Finite ∧ IsSubsetENet T u (eps m) :=
    fun m _ => h_finite_cov (eps m) (h_eps_pos m)
  
  obtain ⟨U_seq, pi_map, hUf, hUs, hUL, hUn, hUc, hUp, h_chain_consistent⟩ :=
    exists_dudley_chain_consistent hU_subset hU_fin D hD δ' L eps h_eps_eq hL_def h_fc
      h_T_nonempty h_finite_cov
  
  rw [← hUL]
  
  have heps_L_le : eps L ≤ δ' := by
    simp only [heps_def]
    have h1 : Real.logb 2 (D / δ') ≤ (↑L : ℝ) := Nat.le_ceil _
    have h2 : D / δ' ≤ (2 : ℝ) ^ (↑L : ℝ) := by
      calc D / δ' = (2 : ℝ) ^ Real.logb 2 (D / δ') :=
            (Real.rpow_logb (by norm_num) (by norm_num) (div_pos hD hδ')).symm
        _ ≤ (2 : ℝ) ^ (↑L : ℝ) :=
            rpow_le_rpow_of_exponent_le (by norm_num : 1 ≤ (2:ℝ)) h1
    have h3 : D ≤ δ' * (2 : ℝ) ^ (↑L : ℝ) := by
      rw [div_le_iff₀ hδ'] at h2; linarith
    rw [rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    rwa [mul_inv_le_iff₀ (rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) _)]
  
  have heps_L1_ge : δ' / 4 ≤ eps (L + 1) := by
    simp only [heps_def]
    
    have hL_pred_lt : (↑(L - 1) : ℝ) < Real.logb 2 (D / δ') := by
      rw [← Nat.lt_ceil]; omega
    have hL_pred_cast : (↑(L - 1) : ℝ) = (↑L : ℝ) - 1 := by
      push_cast [Nat.cast_sub hL_ge_1]; ring
    rw [hL_pred_cast] at hL_pred_lt
    
    have hL1_lt : (↑(L + 1) : ℝ) < Real.logb 2 (D / δ') + 2 := by
      push_cast; linarith
    
    have h2L1 : (2 : ℝ) ^ (↑(L + 1) : ℝ) < 4 * (D / δ') := by
      calc (2 : ℝ) ^ (↑(L + 1) : ℝ)
          < (2 : ℝ) ^ (Real.logb 2 (D / δ') + 2) :=
            rpow_lt_rpow_of_exponent_lt (by norm_num) hL1_lt
        _ = (2 : ℝ) ^ Real.logb 2 (D / δ') * (2 : ℝ) ^ (2 : ℝ) := by
            rw [rpow_add (by norm_num : (0:ℝ) < 2)]
        _ = (D / δ') * 4 := by
            rw [Real.rpow_logb (by norm_num) (by norm_num) (div_pos hD hδ')]
            norm_num
        _ = 4 * (D / δ') := by ring
    
    have h_mul : δ' * (2 : ℝ) ^ (↑(L + 1) : ℝ) < 4 * D := by
      have := mul_lt_mul_of_pos_right h2L1 hδ'
      rw [mul_comm ((2:ℝ) ^ _) δ', mul_comm (4 * (D / δ')) δ'] at this
      rwa [mul_comm δ' (4 * (D / δ')), mul_assoc, div_mul_cancel₀ D (ne_of_gt hδ')] at this
    
    rw [rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    rw [le_mul_inv_iff₀ (rpow_pos_of_pos (by norm_num : (0:ℝ) < 2) _)]
    linarith
  
  have h_chain_mem : ∀ m < L, ∀ u ∈ U_seq (m + 1), pi_map m u ∈ U_seq m :=
    fun m hm u hu => (hUp m hm u hu).1
  have hU1_nonempty : (U_seq 1).Nonempty := by
    by_cases hL1 : L = 1
    · rw [hL1] at hUL; rw [hUL]; exact hU_nonempty
    · have hL2 : 1 < L := by omega
      obtain ⟨t, ht⟩ := h_T_nonempty
      obtain ⟨u, hu, _⟩ := IsSubsetENet.exists_near (hUc 1 hL2) ht
      exact ⟨u, hu⟩
  have h_int_pw : Integrable (fun ω => ⨆ x ∈ U_seq 1, ⨆ y ∈ U_seq 1, |X ω x - X ω y|) P :=
    integrable_pairwise_sup_of_subGaussian h_sg (hUf 1) (hUs 1) hU1_nonempty
  have h_int_step : ∀ k < L - 1, Integrable
      (fun ω => ⨆ z ∈ U_seq (k + 2), |X ω z - X ω (pi_map (k + 1) z)|) P :=
    fun k hk => integrable_step_sup_of_subGaussian h_sg (hUf _) (hUs _) (pi_map (k + 1))
      (fun z hz => hUs (k + 1) (h_chain_mem (k + 1) (by omega) z hz))
  have h_decomp := integral_dudley_chain_bound hL_ge_1 hUf h_chain_mem h_int_pw h_int_step
  
  have h_base_entropy : ∫ ω, (⨆ x ∈ U_seq 1, ⨆ y ∈ U_seq 1, |X ω x - X ω y|) ∂P ≤
      8 * ∫ x in Set.Icc (D / 4) (D / 2), Real.sqrt (Real.log (subsetENetCard T x)) := by
    have h_ncard_1 : (U_seq 1).ncard ≤ subsetENetCard T (D / 2) := by
      rw [hUn 1 (by omega : 1 < L)]
      suffices h : eps 1 = D / 2 by rw [h]
      simp only [heps_def]; push_cast
      rw [rpow_neg (by norm_num : (0:ℝ) ≤ 2), rpow_one]; ring
    have h_diam_1 : ∀ u ∈ U_seq 1, ∀ v ∈ U_seq 1, dist u v ≤ D :=
      fun u hu v hv => h_diam u (hUs 1 hu) v (hUs 1 hv)
    calc ∫ ω, (⨆ x ∈ U_seq 1, ⨆ y ∈ U_seq 1, |X ω x - X ω y|) ∂P
        ≤ 2 * D * Real.sqrt (Real.log (subsetENetCard T (D / 2))) :=
          dudley_base_bound hD.le h_sg (U_seq 1) (hUs 1) (hUf 1) hU1_nonempty h_ncard_1 h_diam_1
      _ ≤ 8 * ∫ x in Set.Icc (D / 4) (D / 2), Real.sqrt (Real.log (subsetENetCard T x)) :=
          dudley_base_bound_integral hD h_finite_cov
  
  have h_step_sum : 2 * ∑ k ∈ Finset.range (L - 1),
      ∫ ω, (⨆ z ∈ U_seq (k + 2), |X ω z - X ω (pi_map (k + 1) z)|) ∂P ≤
      16 * ∫ x in Set.Icc (D * 2 ^ (-(↑L + 1 : ℝ))) (D * 2 ^ (-2 : ℝ)),
      Real.sqrt (Real.log (subsetENetCard T x)) := by
    
    have h_eps_half : ∀ k, eps (k + 1) / 2 = eps (k + 2) := by
      intro k
      simp only [heps_def]
      push_cast
      rw [mul_div_assoc]; congr 1
      conv_rhs => rw [show -(↑k + 2 : ℝ) = -(↑k + 1) - 1 from by push_cast; ring,
                       rpow_sub (by norm_num : (0:ℝ) < 2), rpow_one]
    
    have h_eps_2 : eps 2 = D / 4 := by
      simp only [heps_def]; push_cast
      rw [rpow_neg (by norm_num : (0:ℝ) ≤ 2)]; norm_num; ring
    
    have h_eps_le_D : ∀ m, eps m ≤ D := by
      intro m
      simp only [heps_def]
      exact mul_le_of_le_one_right hD.le (by
        rw [Real.rpow_le_one_iff_of_pos (by norm_num : (0:ℝ) < 2)]
        left; constructor
        · linarith
        · norm_num)
    
    have h_each : ∀ k ∈ Finset.range (L - 1),
        ∫ ω, (⨆ z ∈ U_seq (k + 2), |X ω z - X ω (pi_map (k + 1) z)|) ∂P ≤
        2 * eps (k + 1) * Real.sqrt (Real.log (subsetENetCard T (eps (k + 1) / 2))) := by
      intro k hk_range
      have hk_lt : k < L - 1 := Finset.mem_range.mp hk_range
      apply dudley_step_bound_tight h_sg (U_seq (k + 1)) (U_seq (k + 2))
        (hUs (k + 1)) (hUs (k + 2)) (hUf (k + 2))
      · 
        intro u hu; exact (hUp (k + 1) (by omega) u hu).1
      · 
        exact (h_eps_pos (k + 1)).le
      · 
        intro u hu; exact (hUp (k + 1) (by omega) u hu).2
      · 
        rw [h_eps_half]
        by_cases h_case : k + 2 < L
        · exact le_of_eq (hUn (k + 2) h_case)
        · have hk2_eq : k + 2 = L := by omega
          rw [hk2_eq, hUL]
          exact le_trans hU_ncard (subsetENetCard_antitoneOn_Ioc h_finite_cov
            ⟨h_eps_pos L, h_eps_le_D L⟩ ⟨hδ', le_trans hδ'D (by linarith)⟩ heps_L_le)
      · 
        intro h_eq_1 u hu
        rw [h_eps_half] at h_eq_1
        by_cases h_kL : k + 2 < L
        · 
          exact (h_chain_consistent (k + 1) (by omega) h_eq_1 u hu).symm
        · 
          exfalso
          have hk2_eq : k + 2 = L := by omega
          rw [hk2_eq] at h_eq_1
          have : 2 ≤ subsetENetCard T (eps L) :=
            le_trans hU_single (le_trans hU_ncard (subsetENetCard_antitoneOn_Ioc h_finite_cov
              ⟨h_eps_pos L, h_eps_le_D L⟩ ⟨hδ', le_trans hδ'D (by linarith)⟩ heps_L_le))
          omega
    
    calc 2 * ∑ k ∈ Finset.range (L - 1),
          ∫ ω, (⨆ z ∈ U_seq (k + 2), |X ω z - X ω (pi_map (k + 1) z)|) ∂P
        ≤ 2 * ∑ k ∈ Finset.range (L - 1),
          2 * eps (k + 1) * Real.sqrt (Real.log (subsetENetCard T (eps (k + 1) / 2))) := by
          gcongr with k hk
          exact h_each k hk
      _ = ∑ k ∈ Finset.range (L - 1),
          (4 * eps (k + 1) * Real.sqrt (Real.log (subsetENetCard T (eps (k + 2))))) := by
          rw [Finset.mul_sum]; congr 1; ext k; rw [h_eps_half]; ring
      _ ≤ 16 * ∫ x in Set.Icc (D * 2 ^ (-(↑L + 1 : ℝ))) (D * 2 ^ (-2 : ℝ)),
          Real.sqrt (Real.log (subsetENetCard T x)) := by
        
        set g : ℝ → ℝ := fun x => Real.sqrt (Real.log (subsetENetCard T (max x (eps (L + 1)))))
        
        have hg_antitone : AntitoneOn g (Set.Icc 0 D) := by
          intro x hx y hy hxy; simp only [g]
          have hN_le : subsetENetCard T (max y (eps (L + 1))) ≤
              subsetENetCard T (max x (eps (L + 1))) :=
            subsetENetCard_antitoneOn_Ioc h_finite_cov
              ⟨lt_max_of_lt_right (h_eps_pos _), max_le hx.2 (h_eps_le_D _)⟩
              ⟨lt_max_of_lt_right (h_eps_pos _), max_le hy.2 (h_eps_le_D _)⟩
              (max_le_max_right _ hxy)
          by_cases h0 : subsetENetCard T (max x (eps (L + 1))) = 0
          · have : subsetENetCard T (max y (eps (L + 1))) = 0 :=
              Nat.eq_zero_of_le_zero (h0 ▸ hN_le)
            simp [h0, this]
          by_cases h0' : subsetENetCard T (max y (eps (L + 1))) = 0
          · simp [h0']
          · exact Real.sqrt_le_sqrt (Real.log_le_log
              (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0'))
              (Nat.cast_le.mpr hN_le))
        
        have h_max_eval : ∀ k, k < L - 1 → eps (L + 1) ≤ eps (k + 2) := by
          intro k hk; simp only [heps_def]
          apply mul_le_mul_of_nonneg_left _ hD.le
          apply rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
          simp only [neg_le_neg_iff]; push_cast; exact_mod_cast (by omega : k + 2 ≤ L + 1)
        
        have hg_eval : ∀ k, k < L - 1 →
            g (eps (k + 2)) = Real.sqrt (Real.log (subsetENetCard T (eps (k + 2)))) := by
          intro k hk; simp only [g]; congr 1; congr 1; congr 1; congr 1
          exact max_eq_left (h_max_eval k hk)
        
        have h_sum_rw : ∑ k ∈ Finset.range (L - 1),
            (4 * eps (k + 1) * Real.sqrt (Real.log (subsetENetCard T (eps (k + 2))))) =
            ∑ k ∈ Finset.range (L - 1),
            4 * (D * 2 ^ (-(k + 1 : ℝ))) * g (D * 2 ^ (-(k + 2 : ℝ))) :=
          Finset.sum_congr rfl (fun k hk => by
            rw [← hg_eval k (Finset.mem_range.mp hk)]
            simp only [heps_def]; push_cast; rfl)
        rw [h_sum_rw]
        
        have h_sum_bound := dudley_sum_bound_tight hD hg_antitone L hL_ge_1
        
        have hg_eq_on : ∀ x ∈ Set.Icc (D * 2 ^ (-(↑L + 1 : ℝ))) (D * 2 ^ (-2 : ℝ)),
            g x = Real.sqrt (Real.log (subsetENetCard T x)) := by
          intro x hx; simp only [g]; congr 1; congr 1; congr 1; congr 1
          rw [max_eq_left]
          have : D * 2 ^ (-(↑L + 1 : ℝ)) = eps (L + 1) := by
            simp only [heps_def]; push_cast; ring_nf
          linarith [hx.1]
        calc _ ≤ 16 * ∫ x in Set.Icc (D * 2 ^ (-(↑L + 1 : ℝ))) (D * 2 ^ (-2 : ℝ)), g x :=
            h_sum_bound
          _ = 16 * ∫ x in Set.Icc (D * 2 ^ (-(↑L + 1 : ℝ))) (D * 2 ^ (-2 : ℝ)),
              Real.sqrt (Real.log (subsetENetCard T x)) := by
            congr 1; exact MeasureTheory.setIntegral_congr_fun measurableSet_Icc hg_eq_on
  
  calc ∫ ω, (⨆ u ∈ U_seq L, ⨆ v ∈ U_seq L, |X ω u - X ω v|) ∂P
      ≤ ∫ ω, (⨆ x ∈ U_seq 1, ⨆ y ∈ U_seq 1, |X ω x - X ω y|) ∂P +
        2 * ∑ k ∈ Finset.range (L - 1),
        ∫ ω, (⨆ z ∈ U_seq (k + 2), |X ω z - X ω (pi_map (k + 1) z)|) ∂P := h_decomp
    _ ≤ (8 * ∫ x in Set.Icc (D / 4) (D / 2), Real.sqrt (Real.log (subsetENetCard T x))) +
        (16 * ∫ x in Set.Icc (D * 2 ^ (-(↑L + 1 : ℝ))) (D * 2 ^ (-2 : ℝ)),
        Real.sqrt (Real.log (subsetENetCard T x))) := add_le_add h_base_entropy h_step_sum
    _ ≤ 16 * dudleyEntropyIntegral T (δ' / 4) D := by
      
      set f := fun x : ℝ => Real.sqrt (Real.log (subsetENetCard T x)) with hf_def
      
      have h_D4 : D * (2 : ℝ) ^ (-2 : ℝ) = D / 4 := by
        rw [rpow_neg (by norm_num : (0:ℝ) ≤ 2)]; norm_num; ring
      rw [h_D4]
      
      have ha_ge : δ' / 4 ≤ D * 2 ^ (-(↑L + 1 : ℝ)) := by
        have h_eq : D * 2 ^ (-(↑L + 1 : ℝ)) = eps (L + 1) := by
          simp only [heps_def]; push_cast; ring_nf
        rw [h_eq]; exact heps_L1_ge
      
      have ha_le : D * 2 ^ (-(↑L + 1 : ℝ)) ≤ D / 4 := by
        have h_eq : D * 2 ^ (-(↑L + 1 : ℝ)) = eps (L + 1) := by
          simp only [heps_def]; push_cast; ring_nf
        rw [h_eq]
        have : eps (L + 1) ≤ eps L := by
          simp only [heps_def]
          apply mul_le_mul_of_nonneg_left _ hD.le
          apply rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
          simp only [neg_le_neg_iff]; push_cast; linarith
        linarith [heps_L_le, hδ'D]
      
      have hf_antitone : AntitoneOn f (Set.Icc (δ' / 4) D) := by
        intro x hx y hy hxy
        simp only [f]
        by_cases h : subsetENetCard T y = 0 <;>
          by_cases h' : subsetENetCard T x = 0 <;> simp_all +decide
        · exact False.elim <| by
            simpa [h, h'] using
              subsetENetCard_antitoneOn_Ioc h_finite_cov
                ⟨lt_of_lt_of_le (div_pos hδ' (by norm_num : (0:ℝ) < 4)) hx.1, hx.2⟩
                ⟨lt_of_lt_of_le (div_pos hδ' (by norm_num : (0:ℝ) < 4)) hy.1, hy.2⟩
                hxy
        · exact Real.sqrt_le_sqrt (Real.log_le_log
            (Nat.cast_pos.mpr (Nat.pos_of_ne_zero h))
            (Nat.cast_le.mpr (subsetENetCard_antitoneOn_Ioc h_finite_cov
              ⟨lt_of_lt_of_le (div_pos hδ' (by norm_num : (0:ℝ) < 4)) hx.1, hx.2⟩
              ⟨lt_of_lt_of_le (div_pos hδ' (by norm_num : (0:ℝ) < 4)) hy.1, hy.2⟩
              hxy)))
      
      have hf_int : IntegrableOn f (Set.Icc (δ' / 4) D) :=
        hf_antitone.integrableOn_isCompact isCompact_Icc
      
      have hf_nn : ∀ x : ℝ, 0 ≤ f x := fun x => Real.sqrt_nonneg _
      
      have h_base_nn : 0 ≤ ∫ x in Set.Icc (D / 4) (D / 2), f x ∂ℙ :=
        MeasureTheory.setIntegral_nonneg measurableSet_Icc (fun x _ => hf_nn x)
      
      have h_disj : Disjoint (Set.Ioc (D * 2 ^ (-(↑L + 1 : ℝ))) (D / 4))
          (Set.Ioc (D / 4) (D / 2)) :=
        Set.disjoint_left.mpr fun x hx1 hx2 => absurd hx2.1 (not_lt.mpr hx1.2)
      have h_int_ioc1 : IntegrableOn f
          (Set.Ioc (D * 2 ^ (-(↑L + 1 : ℝ))) (D / 4)) :=
        hf_int.mono_set (Set.Ioc_subset_Icc_self.trans
          (Set.Icc_subset_Icc ha_ge (by linarith : D / 4 ≤ D)))
      have h_int_ioc2 : IntegrableOn f (Set.Ioc (D / 4) (D / 2)) :=
        hf_int.mono_set (Set.Ioc_subset_Icc_self.trans
          (Set.Icc_subset_Icc (by linarith [hδ'D]) (by linarith : D / 2 ≤ D)))
      have h_union := MeasureTheory.setIntegral_union h_disj measurableSet_Ioc
        h_int_ioc1 h_int_ioc2
      rw [Set.Ioc_union_Ioc_eq_Ioc ha_le (by linarith : D / 4 ≤ D / 2)] at h_union
      
      have h_combine :
          ∫ x in Set.Icc (D * 2 ^ (-(↑L + 1 : ℝ))) (D / 4), f x ∂ℙ +
          ∫ x in Set.Icc (D / 4) (D / 2), f x ∂ℙ =
          ∫ x in Set.Icc (D * 2 ^ (-(↑L + 1 : ℝ))) (D / 2), f x ∂ℙ := by
        rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
            MeasureTheory.integral_Icc_eq_integral_Ioc,
            MeasureTheory.integral_Icc_eq_integral_Ioc]
        exact h_union.symm
      
      have h_expand :
          ∫ x in Set.Icc (D * 2 ^ (-(↑L + 1 : ℝ))) (D / 2), f x ∂ℙ ≤
          dudleyEntropyIntegral T (δ' / 4) D := by
        unfold dudleyEntropyIntegral
        exact MeasureTheory.setIntegral_mono_set hf_int
          (Filter.Eventually.of_forall fun x => hf_nn x)
          (Filter.Eventually.of_forall fun x hx =>
            ⟨le_trans ha_ge hx.1, le_trans hx.2 (by linarith)⟩)
      
      nlinarith [h_base_nn, h_combine, h_expand]
end TDudley
