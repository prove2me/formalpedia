-- Prove2me | solution 1 for JailletLu.claim3
-- status  : ACCEPTED   (prove)
-- author  : @KateResearch
-- created : 2026-12-02T14:26:34.153456+00:00
-- url     : https://prove2.me/submissions/6c49154e-5e75-4feb-9e79-2edc2300b68d

import Mathlib
import Definitions.hex_83.hex_36.Def_JailletLu_h
import Definitions.hex_8a.hex_83.Def_JailletLu_g
open JailletLu

private noncomputable def eAvg (u : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.exp (u*t)

private theorem eAvg_cont (u : ℝ) :
    Continuous (fun t : ℝ => Real.exp (u*t)) := by fun_prop

private theorem eAvg_mul (u : ℝ) : u * eAvg u = Real.exp u - 1 := by
  by_cases hu : u = 0
  · simp [hu]
  · unfold eAvg
    rw [intervalIntegral.integral_comp_mul_left Real.exp hu, integral_exp]
    simp only [mul_one, mul_zero, Real.exp_zero, smul_eq_mul]
    field_simp

private theorem eAvg_zero : eAvg 0 = 1 := by simp [eAvg]

private theorem eAvg_strict : StrictMono eAvg := by
  intro u v huv
  unfold eAvg
  apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num) (eAvg_cont u).continuousOn (eAvg_cont v).continuousOn
  · intro t ht
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right huv.le ht.1.le)
  · refine ⟨1, ⟨by norm_num, le_rfl⟩, ?_⟩
    simpa only [mul_one, Real.exp_lt_exp] using huv

private theorem eAvg_convex : ConvexOn ℝ Set.univ eAvg := by
  refine ⟨convex_univ, fun a _ b _ s t hs ht hst => ?_⟩
  simp only [smul_eq_mul]
  unfold eAvg
  have ha : IntervalIntegrable (fun z : ℝ => s * Real.exp (a*z)) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous fun z : ℝ => s * Real.exp (a*z)).intervalIntegrable _ _
  have hb : IntervalIntegrable (fun z : ℝ => t * Real.exp (b*z)) MeasureTheory.volume 0 1 :=
    (by fun_prop : Continuous fun z : ℝ => t * Real.exp (b*z)).intervalIntegrable _ _
  have he : (∫ z in (0:ℝ)..1, s*Real.exp (a*z) + t*Real.exp (b*z)) =
      s*(∫ z in (0:ℝ)..1, Real.exp (a*z)) + t*(∫ z in (0:ℝ)..1, Real.exp (b*z)) := by
    rw [intervalIntegral.integral_add ha hb, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
  rw [← he]
  apply intervalIntegral.integral_mono_on (by norm_num) ((eAvg_cont _).intervalIntegrable _ _)
    (ha.add hb)
  intro z _
  have hc := convexOn_exp.2 (Set.mem_univ (a*z)) (Set.mem_univ (b*z)) hs ht hst
  rw [show (s*a+t*b)*z = s*(a*z)+t*(b*z) by ring]
  simpa only [smul_eq_mul] using hc

private theorem eAvg_neg (u : ℝ) : eAvg (-u) = Real.exp (-u)*eAvg u := by
  by_cases hu : u = 0
  · simp [hu]
  · apply mul_left_cancel₀ hu
    have h1 := eAvg_mul (-u)
    have h2 := eAvg_mul u
    have h3 : Real.exp (-u) * Real.exp u = 1 := by rw [← Real.exp_add]; simp
    linear_combination (-1)*h1 - Real.exp (-u)*h2 - h3

private theorem h_avg (y x : ℝ) : h y x = y*Real.exp (-y)*eAvg (y-x) := by
  unfold h
  split_ifs with hxy
  · subst x; simp [eAvg_zero]
  · have hn : y-x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
    have he : eAvg (y-x) = (Real.exp (y-x)-1)/(y-x) := by
      apply (eq_div_iff hn).2
      rw [mul_comm]; exact eAvg_mul _
    rw [he]
    have hE : Real.exp (y-x)*Real.exp (-y) = Real.exp (-x) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← hE]
    ring

private theorem g_avg (y x : ℝ) :
    g y x = 1-Real.exp (-x)-x*Real.exp (-x)*eAvg (x-y) := by
  unfold g
  rw [h_avg, h_avg, sub_zero]
  have h1 := eAvg_mul y
  have h2 := eAvg_mul (y-x)
  have h3 : eAvg (x-y) = Real.exp (x-y)*eAvg (y-x) := by
    rw [show x-y = -(y-x) by ring, eAvg_neg]
  have e1 : Real.exp (-y)*Real.exp y = 1 := by rw [← Real.exp_add]; simp
  have e2 : Real.exp (-y)*Real.exp (y-x) = Real.exp (-x) := by rw [← Real.exp_add]; congr 1; ring
  have e3 : Real.exp (-x)*Real.exp (x-y) = Real.exp (-y) := by rw [← Real.exp_add]; congr 1; ring
  linear_combination Real.exp (-y)*h1 - Real.exp (-y)*h2 + x*Real.exp (-x)*h3 + e1 - e2 +
    x*eAvg (y-x)*e3

private theorem h_conv (y : ℝ) (hy : 0 ≤ y) : ConvexOn ℝ Set.univ (h y) := by
  refine ⟨convex_univ, fun a _ b _ s t hs ht hst => ?_⟩
  simp only [smul_eq_mul]
  rw [h_avg, h_avg, h_avg]
  have he := eAvg_convex.2 (Set.mem_univ (y-a)) (Set.mem_univ (y-b)) hs ht hst
  simp only [smul_eq_mul] at he
  rw [show y-(s*a+t*b) = s*(y-a)+t*(y-b) by linear_combination (-y)*hst]
  have hm := mul_le_mul_of_nonneg_left he (show 0 ≤ y*Real.exp (-y) by positivity)
  linarith

theorem solution :
    (∀ y : ℝ, 0 ≤ y → y ≤ 1 →
      ConvexOn ℝ (Set.Icc 0 y) (h y) ∧ StrictAntiOn (h y) (Set.Icc 0 y) ∧
      ConcaveOn ℝ (Set.Icc 0 y) (g y) ∧ StrictMonoOn (g y) (Set.Icc 0 y)) ∧
    (∀ x : ℝ, 0 ≤ x → MonotoneOn (fun y => g y x) (Set.Ici x)) ∧
    (∀ x : ℝ, 0 < x → StrictMonoOn (fun y => g y x) (Set.Ici x)) := by
  constructor
  · intro y hy hy1
    have hc : ConvexOn ℝ (Set.Icc 0 y) (h y) :=
      (h_conv y hy).subset (Set.subset_univ _) (convex_Icc _ _)
    have ha : StrictAntiOn (h y) (Set.Icc 0 y) := by
      intro a ha b hb hab
      have hypos : 0 < y := lt_of_le_of_lt ha.1 (lt_of_lt_of_le hab hb.2)
      rw [h_avg, h_avg]
      exact mul_lt_mul_of_pos_left (eAvg_strict (by linarith : y-b < y-a)) (by positivity)
    refine ⟨hc, ha, ⟨convex_Icc _ _, ?_⟩, ?_⟩
    · intro a ha b hb s t hs ht hst
      have hh := hc.2 ha hb hs ht hst
      simp only [smul_eq_mul] at hh ⊢
      unfold g
      linarith [congrArg (fun v : ℝ => v*h y 0) hst]
    · intro a hA b hB hab
      unfold g
      linarith [ha hA hB hab]
  constructor
  · intro x hx a ha b hb hab
    change g a x ≤ g b x
    rw [g_avg, g_avg]
    have he := eAvg_strict.monotone (show x-b ≤ x-a by linarith)
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left he (by positivity)) _
  · intro x hx a ha b hb hab
    change g a x < g b x
    rw [g_avg, g_avg]
    have he := eAvg_strict (show x-b < x-a by linarith)
    exact sub_lt_sub_left (mul_lt_mul_of_pos_left he (by positivity)) _
