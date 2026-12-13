-- Prove2me | solution 1 for RefractedLevy2010.Bridges.mittagLefflerRealSummable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T14:02:29.636434+00:00
-- url     : https://prove2.me/submissions/662aea6a-d39c-4dd4-ad99-efe7e6de603c

import Mathlib

open MeasureTheory Set Filter
open scoped Topology
noncomputable section

theorem solution (β : ℝ) (hβ : 0 < β) (y : ℝ) :
    Summable (fun n : ℕ => y^n / Real.Gamma (β*(n : ℝ)+1)) := by
  let R := (|y|+1) ^ (1/β)
  have hR : 0 < R := Real.rpow_pos_of_pos (by positivity) _
  have hRB : R ^ β = |y|+1 := by
    dsimp [R]
    rw [← Real.rpow_mul (by positivity),one_div,mul_comm β⁻¹ β,mul_inv_cancel₀ hβ.ne',Real.rpow_one]
  let r : ℝ := |y|/(|y|+1)
  have hr : |r| < 1 := by
    have hh : 0 < |y|+1 := by positivity
    rw [abs_of_nonneg (div_nonneg (abs_nonneg _) hh.le),div_lt_one hh]
    linarith
  refine ((summable_geometric_of_abs_lt_one hr).mul_left (Real.exp (R+1))).of_norm_bounded ?_
  intro n
  let b := β*(n:ℝ)
  have hb : 0 ≤ b := mul_nonneg hβ.le (Nat.cast_nonneg n)
  let f := fun t : ℝ => Real.exp (-t)*t^b
  let C : ℝ := Real.exp (-(R+1))*R^b
  have hf : IntegrableOn f (Ioi 0) := by
    have H := integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := b) (by linarith) zero_lt_one
    simpa only [f,Real.rpow_one,mul_comm] using H
  have hf0 : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] f := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi (μ := volume)] with t ht
    exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg ht.le _)
  have hSet : Icc R (R+1) ⊆ Ioi (0:ℝ) := fun t ht => hR.trans_le ht.1
  have hLB : ∀ t ∈ Icc R (R+1), C ≤ f t := by
    intro t ht
    exact mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg ht.2))
      (Real.rpow_le_rpow hR.le ht.1 hb) (Real.rpow_nonneg hR.le _) (Real.exp_pos _).le
  have hG : C ≤ Real.Gamma (b+1) := by
    rw [Real.Gamma_eq_integral (by linarith : 0 < b+1),add_sub_cancel_right]
    change C ≤ ∫ t in Ioi 0,f t
    calc
      C = ∫ t in Icc R (R+1),C := by
        rw [setIntegral_const,Measure.real,Real.volume_Icc]
        have h : R+1-R = 1 := by ring
        simp [h]
      _ ≤ ∫ t in Icc R (R+1),f t := by
        haveI : IsFiniteMeasure (volume.restrict (Icc R (R+1))) :=
          isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
        exact setIntegral_mono_on (integrable_const _) (hf.mono_set hSet) measurableSet_Icc hLB
      _ ≤ _ := setIntegral_mono_set hf hf0 (Eventually.of_forall hSet)
  have hC : 0 < C := mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hR _)
  rw [Real.norm_eq_abs,abs_div,abs_pow,abs_of_pos (hC.trans_le hG)]
  calc
    _ ≤ |y|^n / C := div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg _) _) hC hG
    _ = Real.exp (R+1)*r^n := by
      dsimp only [C,r,b]
      rw [Real.rpow_mul hR.le,Real.rpow_natCast,hRB,div_pow,Real.exp_neg]
      have H : Real.exp (R+1) ≠ 0 := (Real.exp_pos _).ne'
      have H' : |y|+1 ≠ 0 := by positivity
      field_simp
