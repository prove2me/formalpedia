-- Prove2me | solution 1 for CovariateSAA.lemma_2_heteroscedastic
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:11:02.911874+00:00
-- url     : https://prove2.me/submissions/131e05e4-d875-4ffd-90b0-2ccf76c65900

import Mathlib
import Definitions.hex_33.hex_2d.Def_CovariateSAA_Setting
open CovariateSAA


lemma empMean_cs {n : ℕ} (a b : Fin n → ℝ) :
    empMean n (fun i => a i * b i) ≤
      Real.sqrt (empMean n (fun i => a i ^ 2)) * Real.sqrt (empMean n (fun i => b i ^ 2)) := by
  unfold empMean
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : (∑ i, a i * b i) ≤ Real.sqrt ((∑ i, a i ^ 2) * (∑ i, b i ^ 2)) := by
    apply Real.le_sqrt_of_sq_le
    exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  rw [Real.sqrt_mul (by positivity)] at h1
  have e : Real.sqrt ((n:ℝ)⁻¹ * ∑ i, a i ^ 2) * Real.sqrt ((n:ℝ)⁻¹ * ∑ i, b i ^ 2)
      = (n:ℝ)⁻¹ * (Real.sqrt (∑ i, a i ^ 2) * Real.sqrt (∑ i, b i ^ 2)) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    have : Real.sqrt (n:ℝ)⁻¹ * Real.sqrt (n:ℝ)⁻¹ = (n:ℝ)⁻¹ := Real.mul_self_sqrt (by positivity)
    calc _ = (Real.sqrt (n:ℝ)⁻¹ * Real.sqrt (n:ℝ)⁻¹) * (Real.sqrt (∑ i, a i ^ 2) * Real.sqrt (∑ i, b i ^ 2)) := by ring
      _ = _ := by rw [this]
  rw [e]
  exact mul_le_mul_of_nonneg_left h1 (by positivity)

lemma empMean_add {n : ℕ} (a b : Fin n → ℝ) :
    empMean n (fun i => a i + b i) = empMean n a + empMean n b := by
  unfold empMean; rw [Finset.sum_add_distrib]; ring

lemma empMean_const_mul {n : ℕ} (c : ℝ) (a : Fin n → ℝ) :
    empMean n (fun i => c * a i) = c * empMean n a := by
  unfold empMean; rw [← Finset.mul_sum]; ring

lemma empMean_mono {n : ℕ} {a b : Fin n → ℝ} (h : ∀ i, a i ≤ b i) :
    empMean n a ≤ empMean n b := by
  unfold empMean
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => h i) (by positivity)

lemma empMean_nonneg {n : ℕ} {a : Fin n → ℝ} (h : ∀ i, 0 ≤ a i) : 0 ≤ empMean n a := by
  unfold empMean
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => h i)

lemma sqrt_sq_prod {n : ℕ} (s t : Fin n → ℝ) :
    Real.sqrt (empMean n (fun i => (s i * t i) ^ 2)) ≤
      empMean n (fun i => s i ^ 4) ^ ((1:ℝ)/4) * empMean n (fun i => t i ^ 4) ^ ((1:ℝ)/4) := by
  have h := empMean_cs (n := n) (fun i => s i ^ 2) (fun i => t i ^ 2)
  have h' : empMean n (fun i => (s i * t i) ^ 2) ≤
      Real.sqrt (empMean n (fun i => s i ^ 4)) * Real.sqrt (empMean n (fun i => t i ^ 4)) := by
    have e1 : (fun i => (s i * t i) ^ 2) = fun i => s i ^ 2 * t i ^ 2 := by funext i; ring
    have e2 : (fun i => s i ^ 4) = fun i => (s i ^ 2) ^ 2 := by funext i; ring
    have e3 : (fun i => t i ^ 4) = fun i => (t i ^ 2) ^ 2 := by funext i; ring
    rw [e1, e2, e3]; exact h
  have e : ∀ x : ℝ, 0 ≤ x → Real.sqrt (Real.sqrt x) = x ^ ((1:ℝ)/4) := by
    intro x hx
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]; norm_num
  have h0 : 0 ≤ empMean n (fun i => s i ^ 4) := empMean_nonneg fun i => by positivity
  have h0' : 0 ≤ empMean n (fun i => t i ^ 4) := empMean_nonneg fun i => by positivity
  calc _ ≤ Real.sqrt (Real.sqrt (empMean n (fun i => s i ^ 4)) * Real.sqrt (empMean n (fun i => t i ^ 4))) :=
        Real.sqrt_le_sqrt h'
    _ = _ := by rw [Real.sqrt_mul (Real.sqrt_nonneg _), e _ h0, e _ h0']

lemma eps_pointwise {dx dy : ℕ} {Ω : Type*} (D : Data dx dy Ω) (x : Vec dx) (n : ℕ)
    (ω : Ω) (i : Fin n) (hQ : IsUnit (D.Qstar (D.xs i ω))) :
    ‖epsTilde D x n ω i‖ ≤
      ‖D.fhat n ω x - D.fstar x‖ + ‖D.Qhat n ω x - D.Qstar x‖ * ‖D.eps i ω‖ +
      ‖D.Qhat n ω x‖ *
        (‖Ring.inverse (D.Qhat n ω (D.xs i ω)) - Ring.inverse (D.Qstar (D.xs i ω))‖ *
            ‖D.Qstar (D.xs i ω)‖ * ‖D.eps i ω‖ +
          ‖Ring.inverse (D.Qhat n ω (D.xs i ω))‖ *
            ‖D.fstar (D.xs i ω) - D.fhat n ω (D.xs i ω)‖) := by
  set Rh := Ring.inverse (D.Qhat n ω (D.xs i ω)) with hRh
  set Rs := Ring.inverse (D.Qstar (D.xs i ω)) with hRs
  set Qi := D.Qstar (D.xs i ω) with hQi
  have hRQ : Rs * Qi = 1 := Ring.inverse_mul_cancel _ hQ
  set e := D.eps i ω
  have h1 : CovariateSAA.residual D n ω i - e = Rh (D.fstar (D.xs i ω) - D.fhat n ω (D.xs i ω)) +
      (Rh - Rs) (Qi e) := by
    have : e = Rs (Qi e) := by
      have := congrArg (fun T : Vec dy →L[ℝ] Vec dy => T e) hRQ
      simpa using this.symm
    unfold CovariateSAA.residual yobs
    rw [← hRh]
    conv_lhs => rw [this]
    simp only [map_add, map_sub, ContinuousLinearMap.sub_apply]
    have hq : D.Qstar (D.xs i ω) (D.eps i ω) = Qi e := rfl
    rw [hq]
    abel
  have h2 : epsTilde D x n ω i = (D.fhat n ω x - D.fstar x) + (D.Qhat n ω x - D.Qstar x) e +
      D.Qhat n ω x (CovariateSAA.residual D n ω i - e) := by
    unfold epsTilde erScenario fiScenario
    simp only [map_sub, ContinuousLinearMap.sub_apply]
    abel
  rw [h2, h1]
  have b1 : ‖(Rh - Rs) (Qi e)‖ ≤ ‖Rh - Rs‖ * ‖Qi‖ * ‖e‖ := by
    calc _ ≤ ‖Rh - Rs‖ * ‖Qi e‖ := (Rh - Rs).le_opNorm _
      _ ≤ ‖Rh - Rs‖ * (‖Qi‖ * ‖e‖) := by gcongr; exact Qi.le_opNorm _
      _ = _ := by ring
  have b2 : ‖Rh (D.fstar (D.xs i ω) - D.fhat n ω (D.xs i ω))‖ ≤
      ‖Rh‖ * ‖D.fstar (D.xs i ω) - D.fhat n ω (D.xs i ω)‖ := Rh.le_opNorm _
  have b3 : ‖(D.Qhat n ω x - D.Qstar x) e‖ ≤ ‖D.Qhat n ω x - D.Qstar x‖ * ‖e‖ :=
    (D.Qhat n ω x - D.Qstar x).le_opNorm _
  have b4 : ‖D.Qhat n ω x (Rh (D.fstar (D.xs i ω) - D.fhat n ω (D.xs i ω)) + (Rh - Rs) (Qi e))‖ ≤
      ‖D.Qhat n ω x‖ * (‖Rh - Rs‖ * ‖Qi‖ * ‖e‖ + ‖Rh‖ * ‖D.fstar (D.xs i ω) - D.fhat n ω (D.xs i ω)‖) := by
    refine (D.Qhat n ω x).le_opNorm _ |>.trans ?_
    gcongr
    exact (norm_add_le _ _).trans (by linarith)
  calc _ ≤ ‖(D.fhat n ω x - D.fstar x) + (D.Qhat n ω x - D.Qstar x) e‖ + _ := norm_add_le _ _
    _ ≤ ‖D.fhat n ω x - D.fstar x‖ + ‖(D.Qhat n ω x - D.Qstar x) e‖ + _ := by gcongr; exact norm_add_le _ _
    _ ≤ _ := by gcongr

theorem solution {dx dy : ℕ} {Ω : Type*} (D : Data dx dy Ω) (x : Vec dx) (n : ℕ)
    (ω : Ω) (hQ : ∀ i : Fin n, IsUnit (D.Qstar (D.xs i ω))) :
    empMean n (fun i => ‖epsTilde D x n ω i‖) ≤
      ‖D.fhat n ω x - D.fstar x‖ +
      ‖D.Qhat n ω x - D.Qstar x‖ * empMean n (fun i => ‖D.eps i ω‖) +
      ‖D.Qhat n ω x‖ *
        Real.sqrt (empMean n (fun i =>
          ‖Ring.inverse (D.Qhat n ω (D.xs i ω)) - Ring.inverse (D.Qstar (D.xs i ω))‖ ^ 2)) *
        empMean n (fun i => ‖D.Qstar (D.xs i ω)‖ ^ 4) ^ ((1 : ℝ) / 4) *
        empMean n (fun i => ‖D.eps i ω‖ ^ 4) ^ ((1 : ℝ) / 4) +
      ‖D.Qhat n ω x‖ *
        Real.sqrt (empMean n (fun i => ‖Ring.inverse (D.Qhat n ω (D.xs i ω))‖ ^ 2)) *
        Real.sqrt (empMean n (fun i => ‖D.fstar (D.xs i ω) - D.fhat n ω (D.xs i ω)‖ ^ 2)) := by
  set r : Fin n → ℝ := fun i => ‖Ring.inverse (D.Qhat n ω (D.xs i ω)) - Ring.inverse (D.Qstar (D.xs i ω))‖
  set s : Fin n → ℝ := fun i => ‖D.Qstar (D.xs i ω)‖
  set t : Fin n → ℝ := fun i => ‖D.eps i ω‖
  set u : Fin n → ℝ := fun i => ‖Ring.inverse (D.Qhat n ω (D.xs i ω))‖
  set w : Fin n → ℝ := fun i => ‖D.fstar (D.xs i ω) - D.fhat n ω (D.xs i ω)‖
  have hp := fun i => eps_pointwise D x n ω i (hQ i)
  have step1 : empMean n (fun i => ‖epsTilde D x n ω i‖) ≤
      empMean n (fun i => ‖D.fhat n ω x - D.fstar x‖ + (‖D.Qhat n ω x - D.Qstar x‖ * t i +
        ‖D.Qhat n ω x‖ * (r i * s i * t i + u i * w i))) :=
    empMean_mono fun i => by have := hp i; simp only [r, s, t, u, w]; linarith
  rw [empMean_add, empMean_add, empMean_const_mul, empMean_const_mul, empMean_add] at step1
  have hc : empMean n (fun _ => ‖D.fhat n ω x - D.fstar x‖) ≤ ‖D.fhat n ω x - D.fstar x‖ := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [empMean]
    · unfold empMean; simp; field_simp; rfl
  have cs1 : empMean n (fun i => u i * w i) ≤ Real.sqrt (empMean n (fun i => u i ^ 2)) *
      Real.sqrt (empMean n (fun i => w i ^ 2)) := empMean_cs u w
  have cs2 : empMean n (fun i => r i * s i * t i) ≤ Real.sqrt (empMean n (fun i => r i ^ 2)) *
      (empMean n (fun i => s i ^ 4) ^ ((1:ℝ)/4) * empMean n (fun i => t i ^ 4) ^ ((1:ℝ)/4)) := by
    calc _ = empMean n (fun i => r i * (s i * t i)) := by unfold empMean; simp [mul_assoc]
      _ ≤ Real.sqrt (empMean n (fun i => r i ^ 2)) * Real.sqrt (empMean n (fun i => (s i * t i) ^ 2)) :=
          empMean_cs r _
      _ ≤ _ := by gcongr; exact sqrt_sq_prod s t
  have hB := norm_nonneg (D.Qhat n ω x)
  have : ‖D.Qhat n ω x‖ * empMean n (fun i => r i * s i * t i) +
      ‖D.Qhat n ω x‖ * empMean n (fun i => u i * w i) ≤
      ‖D.Qhat n ω x‖ * (Real.sqrt (empMean n (fun i => r i ^ 2)) *
      (empMean n (fun i => s i ^ 4) ^ ((1:ℝ)/4) * empMean n (fun i => t i ^ 4) ^ ((1:ℝ)/4))) +
      ‖D.Qhat n ω x‖ * (Real.sqrt (empMean n (fun i => u i ^ 2)) *
      Real.sqrt (empMean n (fun i => w i ^ 2))) := by
    gcongr
  have e1 : ‖D.Qhat n ω x‖ * Real.sqrt (empMean n fun i => r i ^ 2) *
        empMean n (fun i => s i ^ 4) ^ ((1:ℝ)/4) * empMean n (fun i => t i ^ 4) ^ ((1:ℝ)/4) =
      ‖D.Qhat n ω x‖ * (Real.sqrt (empMean n (fun i => r i ^ 2)) *
      (empMean n (fun i => s i ^ 4) ^ ((1:ℝ)/4) * empMean n (fun i => t i ^ 4) ^ ((1:ℝ)/4))) := by ring
  have e2 : ‖D.Qhat n ω x‖ * Real.sqrt (empMean n fun i => u i ^ 2) *
      Real.sqrt (empMean n fun i => w i ^ 2) = ‖D.Qhat n ω x‖ * (Real.sqrt (empMean n (fun i => u i ^ 2)) *
      Real.sqrt (empMean n (fun i => w i ^ 2))) := by ring
  show _ ≤ _ + _ * empMean n t + _ + _
  rw [e1, e2]
  linarith [hc]
