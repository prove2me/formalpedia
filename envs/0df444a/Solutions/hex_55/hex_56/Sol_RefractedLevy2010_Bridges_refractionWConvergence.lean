-- Prove2me | solution 1 for RefractedLevy2010.Bridges.refractionWConvergence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:44:02.076857+00:00
-- url     : https://prove2.me/submissions/2e411f73-015b-4302-8e15-fbcfc5a6cf03

import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model
import Theorems.hex_53.hex_b1.Thm_RefractedLevy2010_Bridges_reflectedAbsolutelyContinuous
import Theorems.hex_4d.hex_ff.Thm_RefractedLevy2010_Bridges_uniformWeightedDerivativeLimit

open MeasureTheory Set Filter RefractedLevy2010
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 500000

private theorem acTranslate (F : ℝ → ℝ) (a b y : ℝ) (hab : a ≤ b)
    (hF : AbsolutelyContinuousOnInterval F (a-y) (b-y)) :
    AbsolutelyContinuousOnInterval (fun s => F (s-y)) a b := by
  have hF' : AbsolutelyContinuousOnInterval F (0-(y-a)) (0-(y-b)) := by
    simpa only [zero_sub,neg_sub] using hF
  have h₁ := Bridges.reflectedAbsolutelyContinuous F (y-b) (y-a) 0 (by linarith) hF'
  have h₂ := Bridges.reflectedAbsolutelyContinuous (fun s => F (0-s)) a b y hab h₁
  simpa only [zero_sub,neg_sub] using h₂

private theorem uniformSubConst (Fn : ℕ → ℝ → ℝ) (F : ℝ → ℝ) (a b y : ℝ) (hab : a ≤ b)
    (h : TendstoUniformlyOn Fn F atTop (Icc (a-y) (b-y))) :
    TendstoUniformlyOn (fun n s => Fn n (s-y)) (fun s => F (s-y)) atTop (uIcc a b) := by
  rw [Metric.tendstoUniformlyOn_iff] at *
  intro ε hε
  filter_upwards [h ε hε] with n hn s hs
  rw [uIcc_of_le hab] at hs
  exact hn _ ⟨by linarith [hs.1],by linarith [hs.2]⟩

private theorem uniformConstSub (Fn : ℕ → ℝ → ℝ) (F : ℝ → ℝ) (a b x : ℝ) (hab : a ≤ b)
    (h : TendstoUniformlyOn Fn F atTop (Icc (x-b) (x-a))) :
    TendstoUniformlyOn (fun n s => Fn n (x-s)) (fun s => F (x-s)) atTop (uIcc a b) := by
  rw [Metric.tendstoUniformlyOn_iff] at *
  intro ε hε
  filter_upwards [h ε hε] with n hn s hs
  rw [uIcc_of_le hab] at hs
  exact hn _ ⟨by linarith [hs.2],by linarith [hs.1]⟩

private theorem reverseZero (V W : ℝ → ℝ) (x b y : ℝ) (hxb : x < b)
    (hV : ∀ t < 0, V t = 0) :
    (∫ z in b..x, V (x-z)*deriv W (z-y)) = 0 := by
  rw [intervalIntegral.integral_symm,neg_eq_zero,intervalIntegral.integral_of_le hxb.le]
  have hE : ∀ z ∈ Ioc x b, V (x-z)*deriv W (z-y) = 0 := by
    intro z hz
    rw [hV _ (sub_neg.mpr hz.1),zero_mul]
  rw [setIntegral_congr_fun measurableSet_Ioc hE,integral_zero]

theorem solution (W V : ℝ → ℝ) (Wn Vn : ℕ → ℝ → ℝ) (δ b x y : ℝ) (hy : y ≤ b)
    (hV0 : ∀ z < 0, V z = 0) (hVn0 : ∀ n z, z < 0 → Vn n z = 0)
    (hWp : ∀ z, Tendsto (fun n => Wn n z) atTop (𝓝 (W z)))
    (hWm : ∀ n, Monotone (Wn n))
    (hWc : ∀ a c, 0 ≤ a → a ≤ c → AbsolutelyContinuousOnInterval W a c)
    (hWnc : ∀ n a c, 0 ≤ a → a ≤ c → AbsolutelyContinuousOnInterval (Wn n) a c)
    (hVc : ∀ a c, 0 ≤ a → a ≤ c → AbsolutelyContinuousOnInterval V a c)
    (hVnc : ∀ n a c, 0 ≤ a → a ≤ c → AbsolutelyContinuousOnInterval (Vn n) a c)
    (hWu : ∀ a c, 0 ≤ a → a ≤ c → TendstoUniformlyOn Wn W atTop (Icc a c))
    (hVu : ∀ a c, 0 ≤ a → a ≤ c → TendstoUniformlyOn Vn V atTop (Icc a c)) :
    Tendsto (fun n => w (Wn n) (Vn n) δ b x y) atTop (𝓝 (w W V δ b x y)) := by
  by_cases hxb : x < b
  · simp only [w,reverseZero _ _ x b y hxb hV0,reverseZero _ _ x b y hxb (hVn0 _),mul_zero,add_zero]
    exact hWp (x-y)
  have hbx := le_of_not_gt hxb
  let F (s : ℝ) := W (s-y)
  let G (s : ℝ) := V (x-s)
  let Fn (n : ℕ) (s : ℝ) := Wn n (s-y)
  let Gn (n : ℕ) (s : ℝ) := Vn n (x-s)
  have hF : AbsolutelyContinuousOnInterval F b x :=
    acTranslate W b x y hbx (hWc (b-y) (x-y) (sub_nonneg.mpr hy) (sub_le_sub_right hbx y))
  have hFn (n : ℕ) : AbsolutelyContinuousOnInterval (Fn n) b x :=
    acTranslate (Wn n) b x y hbx (hWnc n _ _ (sub_nonneg.mpr hy) (sub_le_sub_right hbx y))
  have hG : AbsolutelyContinuousOnInterval G b x :=
    Bridges.reflectedAbsolutelyContinuous V b x x hbx (hVc _ _ (by simp) (by simp [sub_nonneg.mpr hbx]))
  have hGn (n : ℕ) : ContinuousOn (Gn n) (uIcc b x) :=
    (Bridges.reflectedAbsolutelyContinuous (Vn n) b x x hbx
      (hVnc n _ _ (by simp) (by simp [sub_nonneg.mpr hbx]))).continuousOn
  have hL := Bridges.uniformWeightedDerivativeLimit F G Fn Gn b x hbx hF hG hFn hGn
    (fun n _ _ h => hWm n (sub_le_sub_right h y))
    (uniformSubConst Wn W b x y hbx (hWu _ _ (sub_nonneg.mpr hy) (sub_le_sub_right hbx y)))
    (uniformConstSub Vn V b x x hbx (hVu _ _ (by simp) (by simp [sub_nonneg.mpr hbx])))
  simpa only [w,F,G,Fn,Gn,deriv_comp_sub_const] using (hWp (x-y)).add (hL.const_mul δ)
