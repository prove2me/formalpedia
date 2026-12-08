-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.compensated_primitive_near_secant
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T12:29:06.475942+00:00
-- url     : https://prove2.me/submissions/949eb960-acea-4872-a7c3-d0c4d8386068

import Theorems.hex_03.hex_06.Thm_LoeffenRenaud2010_Bridges_uniform_secant_error_of_lipschitz_derivative
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

open Set
set_option autoImplicit false

theorem solution (I W : ℝ → ℝ) (a b M x z y : ℝ)
    (hM : 0 ≤ M) (hxz : x < z) (hy : y < 0)
    (hlo : a ≤ x+y) (hhi : z ≤ b)
    (hI : ∀ t ∈ Icc a b, HasDerivAt I (W t) t)
    (hW : ∀ t ∈ Icc a b, DifferentiableAt ℝ W t)
    (hLip : ∀ t ∈ Icc a b, ∀ u ∈ Icc a b, |deriv W t-deriv W u| ≤ M*|t-u|) :
    ‖slope (fun t => I (t+y)-I t-y*W t) x z‖ ≤ M*y^2 := by
  let G := fun t => I (t+y)-I t-y*W t
  have hbox (t : ℝ) (ht : t ∈ Icc x z) : t ∈ Icc a b ∧ t+y ∈ Icc a b := by
    refine ⟨⟨?_,ht.2.trans hhi⟩,⟨?_,?_⟩⟩ <;> linarith [ht.1,ht.2]
  have hG (t : ℝ) (ht : t ∈ Icc x z) :
      HasDerivAt G (W (t+y)-W t-y*deriv W t) t := by
    have H := hbox t ht
    have hs : HasDerivAt (fun u : ℝ => u+y) 1 t := (hasDerivAt_id t).add_const y
    have hshift : HasDerivAt (fun u => I (u+y)) (W (t+y)) t := by
      simpa [Function.comp_def] using (hI (t+y) H.2).comp t hs
    exact (hshift.sub (hI t H.1)).sub ((hW t H.1).hasDerivAt.const_mul y)
  have hc : ContinuousOn G (Icc x z) := fun t ht => (hG t ht).continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ G (Ioo x z) := fun t ht =>
    (hG t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope' G hxz hc hd
  rw [← he,(hG t (Ioo_subset_Icc_self ht)).deriv,Real.norm_eq_abs]
  have H := hbox t (Ioo_subset_Icc_self ht)
  have hcW : ContinuousOn W (Icc a b) := fun s hs => (hW s hs).continuousAt.continuousWithinAt
  have hne : t+y ≠ t := by linarith
  have hB := LoeffenRenaud2010.Bridges.uniform_secant_error_of_lipschitz_derivative
    W a b M hM hcW (fun s hs => hW s (Ioo_subset_Icc_self hs)) hLip t (t+y) H.1 H.2 hne
  have hs : W (t+y)-W t-y*deriv W t =
      y*(slope W t (t+y)-deriv W t) := by
    rw [slope_def_field,show t+y-t=y by ring]
    field_simp [hy.ne]
  rw [hs,abs_mul]
  have h := mul_le_mul_of_nonneg_left hB (abs_nonneg y)
  rw [show t+y-t=y by ring] at h
  apply h.trans_eq
  rw [abs_of_neg hy]
  ring
