-- Prove2me | solution 1 for DynThreshRD.sparse_conditions
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:17:32.281273+00:00
-- url     : https://prove2.me/submissions/b10b1531-4c20-41c7-9044-725446961969

import Theorems.hex_50.hex_32.Thm_DynThreshRD_sparse_first_stage
import Theorems.hex_10.hex_bc.Thm_DynThreshRD_sparse_assumptions56
import Theorems.hex_87.hex_60.Thm_DynThreshRD_sparse_joint_derivatives
import Theorems.hex_39.hex_e5.Thm_DynThreshRD_sparse_rates
import Theorems.hex_47.hex_c4.Thm_DynThreshRD_sparse_moment_bounds
open DynThreshRD DynThreshRD.SparseDesign MeasureTheory ProbabilityTheory Filter Asymptotics Set
open scoped ENNReal Topology
noncomputable section
theorem solution :
    Thm5Conditions_v2 model ⊤ (1/2) 0 density triangle bandwidth id ∧
    Thm4Conditions model ⊤ (1/2) 0 density triangle bandwidth id := by
  obtain ⟨hp,ho,hn,hlog,htail,_⟩ := sparse_rates
  obtain ⟨h3,h4⟩ := sparse_first_stage
  have hd : DiscountOK ⊤ (1/2) := by norm_num [DiscountOK]
  have ht : ObservedHorizon ⊤ id := by
    refine ⟨fun k hk => ?_,fun _ => tendsto_id⟩
    simp at hk
  have hc : Thm5PopConditions model ⊤ (1/2) 0 density triangle bandwidth id :=
    ⟨hd,h3,h4,sparse_assumptions56,ht,hp,ho,fun _ => ⟨hlog,htail⟩⟩
  refine ⟨⟨⟨hc,hn⟩,sparse_joint_derivatives,sparse_moment_bounds.2.2⟩,
    hd,h3,h4,?_,ht,hp,?_,hn,?_⟩
  · obtain ⟨η,b,m,h,_⟩ := sparse_assumptions56
    exact ⟨η,b,m,h⟩
  · apply ho.trans_tendsto
    exact (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/5)).comp tendsto_natCast_atTop_atTop |>.congr fun _ => by simp [neg_div]
  · intro _
    refine ⟨2,by norm_num,?_⟩
    filter_upwards [htail.bound (by norm_num : (0:ℝ)<1),eventually_ge_atTop 1] with n he hn
    simp only [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ ((n:ℝ)+1)*(1/2:ℝ)^(n+1)),abs_of_nonneg (pow_nonneg (hp n).le 3),one_mul] at he
    have hx : (1/2:ℝ)^n ≤ ((n:ℝ)+1)*(1/2:ℝ)^(n+1) := by
      rw [pow_succ]; nlinarith [mul_le_mul_of_nonneg_right (show (1:ℝ) ≤ n by exact_mod_cast hn) (pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) n)]
    norm_num [Real.rpow_natCast] at *
    exact hx.trans he
