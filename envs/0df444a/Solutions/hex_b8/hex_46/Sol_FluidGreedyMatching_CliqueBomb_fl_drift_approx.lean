-- Prove2me | solution 1 for FluidGreedyMatching.CliqueBomb.fl_drift_approx
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:01:55.598057+00:00
-- url     : https://prove2.me/submissions/8232f8e6-b557-40d0-8044-baf1d7ce7054

import Mathlib
import Definitions.hex_97.hex_67.Def_FluidGreedyMatching_CliqueBomb_FLCore

set_option autoImplicit false
open MeasureTheory Filter
open scoped Topology

namespace FLHelp_driftapprox

theorem div_approx {A B U u M N e : ℝ} (hN : 0 < N) (he : 0 < e) (hU : U = N * u)
    (hu : 2 * e ≤ u) (hAB : |A - N * B| ≤ M) : |A / U - B / u| ≤ M / (2 * e) / N := by
  have hu0 : 0 < u := by linarith
  have h1 : A / U - B / u = (A - N * B) / (N * u) := by
    rw [hU]; field_simp
  rw [h1, abs_div, abs_of_pos (mul_pos hN hu0)]
  have hM : 0 ≤ M := le_trans (abs_nonneg _) hAB
  rw [div_div, div_le_div_iff₀ (mul_pos hN hu0) (mul_pos (by linarith) hN)]
  calc |A - N * B| * (2 * e * N) ≤ M * (N * u) := by
        apply mul_le_mul hAB (by nlinarith) (by positivity) hM
    _ = M * (N * u) := rfl

theorem abs_le_of_eq4 {x a b c d A B C D M : ℝ} (h : x = a + b + c + d) (ha : |a| ≤ A)
    (hb : |b| ≤ B) (hc : |c| ≤ C) (hd : |d| ≤ D) (hM : A + B + C + D ≤ M) : |x| ≤ M := by
  rw [h]
  calc |a + b + c + d| ≤ |a + b + c| + |d| := abs_add_le _ _
    _ ≤ |a + b| + |c| + |d| := by gcongr; exact abs_add_le _ _
    _ ≤ |a| + |b| + |c| + |d| := by gcongr; exact abs_add_le _ _
    _ ≤ M := by linarith

theorem abs_k_mul {k x X : ℝ} (hk : k = 0 ∨ k = 1) (h : |x| ≤ X) : |k * x| ≤ X := by
  rcases hk with rfl | rfl
  · simp; exact le_trans (abs_nonneg _) h
  · simpa using h

theorem abs_neg_le {x X : ℝ} (h : |x| ≤ X) : |-x| ≤ X := by rwa [abs_neg]

/-- L1: `N²p/(Nη+δ)` vs `Np/η`. -/
theorem L1 {N e η δ p P d : ℝ} (hN : 0 < N) (he : 0 < e) (hη : e ≤ η) (hδ0 : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (hp0 : 0 ≤ p) (hpP : p ≤ P) (hd : d = N * η + δ) :
    |N ^ 2 * p / d - N * p / η| ≤ P / e ^ 2 := by
  have hη0 : 0 < η := by linarith
  have hNη : 0 < N * η := mul_pos hN hη0
  have hd0 : 0 < d := by rw [hd]; linarith
  have h1 : N ^ 2 * p / d - N * p / η = -(N * p * δ / (η * d)) := by
    rw [hd]; field_simp; ring
  rw [h1, abs_neg, abs_of_nonneg (div_nonneg (mul_nonneg (mul_nonneg hN.le hp0) hδ0)
    (mul_pos hη0 hd0).le)]
  rw [div_le_div_iff₀ (mul_pos hη0 hd0) (pow_pos he 2)]
  have hdη : N * η ≤ d := by rw [hd]; linarith
  have hee : e * e ≤ η * η := mul_le_mul hη hη he.le hη0.le
  -- N p δ e² ≤ P η d
  calc N * p * δ * e ^ 2 ≤ N * P * 1 * (η * η) := by
        have hP0 : 0 ≤ P := le_trans hp0 hpP
        have := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hpP hN.le) hδ1 hδ0
          (mul_nonneg hN.le hP0)) (by nlinarith : e ^ 2 ≤ η * η) (pow_nonneg he.le 2)
          (by positivity)
        linarith
    _ = P * (η * (N * η)) := by ring
    _ ≤ P * (η * d) := by
        have hP0 : 0 ≤ P := le_trans hp0 hpP
        apply mul_le_mul_of_nonneg_left _ hP0
        exact mul_le_mul_of_nonneg_left hdη hη0.le

/-- L2: `Nq/(Nη+δ)` is small. -/
theorem L2 {N e η δ q Q d : ℝ} (hN : 0 < N) (he : 0 < e) (hη : e ≤ η) (hδ0 : 0 ≤ δ)
    (hq0 : 0 ≤ q) (hqQ : q ≤ Q) (hd : d = N * η + δ) :
    |N * q / d| ≤ Q / e := by
  have hη0 : 0 < η := by linarith
  have hd0 : 0 < d := by rw [hd]; nlinarith
  rw [abs_of_nonneg (by positivity), div_le_div_iff₀ hd0 he]
  have hdη : N * e ≤ d := by rw [hd]; nlinarith
  have hQ0 : 0 ≤ Q := le_trans hq0 hqQ
  calc N * q * e ≤ N * Q * e := by gcongr
    _ = Q * (N * e) := by ring
    _ ≤ Q * d := mul_le_mul_of_nonneg_left hdη hQ0

/-- L3: `N²ab/(Nb+1)` vs `Na`. -/
theorem L3 {N e a b A : ℝ} (hN : 0 < N) (he : 0 < e) (hb : e ≤ b) (ha0 : 0 ≤ a)
    (haA : a ≤ A) : |N ^ 2 * (a * b) / (N * b + 1) - N * a| ≤ A / e := by
  have hb0 : 0 < b := by linarith
  have hd0 : 0 < N * b + 1 := by positivity
  have h1 : N ^ 2 * (a * b) / (N * b + 1) - N * a = -(N * a / (N * b + 1)) := by
    field_simp; ring
  rw [h1, abs_neg]
  exact L2 hN he hb zero_le_one ha0 haA (by ring)

end FLHelp_driftapprox

open FluidGreedyMatching.CliqueBomb
open FLHelp_driftapprox

set_option maxHeartbeats 4000000 in
theorem solution (κ : Bool) (e : ℝ) (he : 0 < e) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℝ) (c : Vec 8), 0 < N → inBox e (N⁻¹ • c) →
      ∀ i, |exactDrift κ c i - limDrift κ (N⁻¹ • c) i| ≤ C / N := by
  refine ⟨9 / e ^ 3 + 3 / e ^ 2, by positivity, ?_⟩
  intro N c hN hbox i
  obtain ⟨z, rfl⟩ : ∃ z : Vec 8, c = N • z :=
    ⟨N⁻¹ • c, by rw [smul_smul, mul_inv_cancel₀ hN.ne', one_smul]⟩
  rw [smul_smul, inv_mul_cancel₀ hN.ne', one_smul] at hbox ⊢
  obtain ⟨hb, he0, he1⟩ := hbox
  have hC : (2 * (9 / e ^ 2) + 2 * (3 / e)) / (2 * e) / N = (9 / e ^ 3 + 3 / e ^ 2) / N := by
    congr 1; field_simp
  rw [← hC]
  have hA : ∀ w : Vec 8, activeMass w = w 0 + w 1 + w 2 + w 3 + 2 * w 4 + w 5 + w 6 :=
    fun w => rfl
  obtain ⟨h0a, h0b⟩ := hb 0
  obtain ⟨h1a, h1b⟩ := hb 1
  obtain ⟨h2a, h2b⟩ := hb 2
  obtain ⟨h3a, h3b⟩ := hb 3
  obtain ⟨h4a, h4b⟩ := hb 4
  obtain ⟨h5a, h5b⟩ := hb 5
  obtain ⟨h6a, h6b⟩ := hb 6
  have hk : (if κ then (1:ℝ) else 0) = 0 ∨ (if κ then (1:ℝ) else 0) = 1 := by
    cases κ <;> simp
  fin_cases i <;>
    simp only [exactDrift, limDrift, hA, Pi.smul_apply, smul_eq_mul, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val] <;>
    generalize (if κ then (1:ℝ) else 0) = k at hk ⊢ <;>
    generalize z 0 = a0 at * <;> generalize z 1 = a1 at * <;> generalize z 2 = a2 at * <;>
    generalize z 3 = a3 at * <;> generalize z 4 = a4 at * <;> generalize z 5 = a5 at * <;>
    generalize z 6 = a6 at *
  all_goals
    have hk0 : 0 ≤ k := by rcases hk with rfl | rfl <;> norm_num
    have hk1 : k ≤ 1 := by rcases hk with rfl | rfl <;> norm_num
    have hEX : e ≤ k * a0 + a1 + a4 + a5 := by nlinarith
    have hEY : e ≤ k * a1 + a0 + a4 + a6 := by nlinarith
    have hDX : 1 + k * (N * a0 - 1) + N * a1 + N * a4 + N * a5 =
        N * (k * a0 + a1 + a4 + a5) + (1 - k) := by ring
    have hDY : 1 + k * (N * a1 - 1) + N * a0 + N * a4 + N * a6 =
        N * (k * a1 + a0 + a4 + a6) + (1 - k) := by ring
    have hδ0 : 0 ≤ 1 - k := by linarith
    have hδ1 : 1 - k ≤ 1 := by linarith
    have hX0 : 0 ≤ 9 / e ^ 2 := by positivity
    have hY0 : 0 ≤ 3 / e := by positivity
  · refine div_approx hN he (by ring) (by linarith) ?_
    refine abs_le_of_eq4 (a := -(k * (N ^ 2 * (a0 ^ 2) / (1 + k * (N * a0 - 1) + N * a1 + N * a4 + N * a5)
        - N * (a0 ^ 2) / (k * a0 + a1 + a4 + a5))) - k * (-(N * a0 / (1 + k * (N * a0 - 1) + N * a1 + N * a4 + N * a5))))
      (b := -(N ^ 2 * (a0 * a1) / (1 + k * (N * a1 - 1) + N * a0 + N * a4 + N * a6) - N * (a0 * a1) / (k * a1 + a0 + a4 + a6)))
      (c := -(N ^ 2 * (a4 * a0) / (N * a0 + 1) - N * a4)) (d := 0)
      (A := (9 / e ^ 2) + (3 / e)) (B := (9 / e ^ 2)) (C := (3 / e)) (D := 0) (by ring) ?_ ?_ ?_ (by simp) (by linarith)
    · refine (abs_sub _ _).trans ?_
      refine add_le_add (abs_neg_le (abs_k_mul hk (L1 hN he hEX hδ0 hδ1 (by positivity) (by nlinarith) hDX))) ?_
      exact abs_k_mul hk (abs_neg_le (L2 hN he hEX hδ0 h0a h0b hDX))
    · exact abs_neg_le (L1 hN he hEY hδ0 hδ1 (by positivity) (by nlinarith) hDY)
    · exact abs_neg_le (L3 hN he he0 h4a h4b)
  · refine div_approx hN he (by ring) (by linarith) ?_
    refine abs_le_of_eq4 (a := -(k * (N ^ 2 * (a1 ^ 2) / (1 + k * (N * a1 - 1) + N * a0 + N * a4 + N * a6) - N * (a1 ^ 2) / (k * a1 + a0 + a4 + a6))) - k * (-(N * a1 / (1 + k * (N * a1 - 1) + N * a0 + N * a4 + N * a6))))
      (b := -(N ^ 2 * (a0 * a1) / (1 + k * (N * a0 - 1) + N * a1 + N * a4 + N * a5) - N * (a0 * a1) / (k * a0 + a1 + a4 + a5)))
      (c := -(N ^ 2 * (a4 * a1) / (N * a1 + 1) - N * a4)) (d := 0)
      (A := (9 / e ^ 2) + (3 / e)) (B := (9 / e ^ 2)) (C := (3 / e)) (D := 0) (by ring) ?_ ?_ ?_ (by simp) (by linarith)
    · refine (abs_sub _ _).trans ?_
      refine add_le_add (abs_neg_le (abs_k_mul hk (L1 hN he hEY hδ0 hδ1 (by positivity) (by nlinarith) hDY))) ?_
      exact abs_k_mul hk (abs_neg_le (L2 hN he hEY hδ0 h1a h1b hDY))
    · exact abs_neg_le (L1 hN he hEX hδ0 hδ1 (by positivity) (by nlinarith) hDX)
    · exact abs_neg_le (L3 hN he he1 h4a h4b)
  · refine div_approx hN he (by ring) (by linarith) ?_
    refine abs_le_of_eq4 (a := -(N * a0 / (1 + k * (N * a0 - 1) + N * a1 + N * a4 + N * a5))) (b := 0) (c := 0) (d := 0)
      (A := (3 / e)) (B := 0) (C := 0) (D := 0) (by ring) ?_ (by simp) (by simp) (by simp) (by linarith)
    exact abs_neg_le (L2 hN he hEX hδ0 h0a h0b hDX)
  · refine div_approx hN he (by ring) (by linarith) ?_
    refine abs_le_of_eq4 (a := -(N * a1 / (1 + k * (N * a1 - 1) + N * a0 + N * a4 + N * a6))) (b := 0) (c := 0) (d := 0)
      (A := (3 / e)) (B := 0) (C := 0) (D := 0) (by ring) ?_ (by simp) (by simp) (by simp) (by linarith)
    exact abs_neg_le (L2 hN he hEY hδ0 h1a h1b hDY)
  · refine div_approx hN he (by ring) (by linarith) ?_
    refine abs_le_of_eq4 (a := -(N ^ 2 * (a0 * a4) / (1 + k * (N * a0 - 1) + N * a1 + N * a4 + N * a5) - N * (a0 * a4) / (k * a0 + a1 + a4 + a5))) (b := -(N ^ 2 * (a1 * a4) / (1 + k * (N * a1 - 1) + N * a0 + N * a4 + N * a6) - N * (a1 * a4) / (k * a1 + a0 + a4 + a6))) (c := 0) (d := 0)
      (A := (9 / e ^ 2)) (B := (9 / e ^ 2)) (C := 0) (D := 0) (by ring) ?_ ?_ (by simp) (by simp) (by linarith)
    · exact abs_neg_le (L1 hN he hEX hδ0 hδ1 (by positivity) (by nlinarith) hDX)
    · exact abs_neg_le (L1 hN he hEY hδ0 hδ1 (by positivity) (by nlinarith) hDY)
  · refine div_approx hN he (by ring) (by linarith) ?_
    refine abs_le_of_eq4 (a := (N ^ 2 * (a1 * a4) / (1 + k * (N * a1 - 1) + N * a0 + N * a4 + N * a6) - N * (a1 * a4) / (k * a1 + a0 + a4 + a6))) (b := N ^ 2 * (a4 * a1) / (N * a1 + 1) - N * a4)
      (c := -(N ^ 2 * (a0 * a5) / (1 + k * (N * a0 - 1) + N * a1 + N * a4 + N * a5) - N * (a0 * a5) / (k * a0 + a1 + a4 + a5))) (d := 0)
      (A := (9 / e ^ 2)) (B := (3 / e)) (C := (9 / e ^ 2)) (D := 0) (by ring) ?_ ?_ ?_ (by simp) (by linarith)
    · exact L1 hN he hEY hδ0 hδ1 (by positivity) (by nlinarith) hDY
    · exact L3 hN he he1 h4a h4b
    · exact abs_neg_le (L1 hN he hEX hδ0 hδ1 (by positivity) (by nlinarith) hDX)
  · refine div_approx hN he (by ring) (by linarith) ?_
    refine abs_le_of_eq4 (a := (N ^ 2 * (a0 * a4) / (1 + k * (N * a0 - 1) + N * a1 + N * a4 + N * a5) - N * (a0 * a4) / (k * a0 + a1 + a4 + a5))) (b := N ^ 2 * (a4 * a0) / (N * a0 + 1) - N * a4)
      (c := -(N ^ 2 * (a1 * a6) / (1 + k * (N * a1 - 1) + N * a0 + N * a4 + N * a6) - N * (a1 * a6) / (k * a1 + a0 + a4 + a6))) (d := 0)
      (A := (9 / e ^ 2)) (B := (3 / e)) (C := (9 / e ^ 2)) (D := 0) (by ring) ?_ ?_ ?_ (by simp) (by linarith)
    · exact L1 hN he hEX hδ0 hδ1 (by positivity) (by nlinarith) hDX
    · exact L3 hN he he0 h4a h4b
    · exact abs_neg_le (L1 hN he hEY hδ0 hδ1 (by positivity) (by nlinarith) hDY)
  · refine div_approx hN he (by ring) (by linarith) ?_
    refine abs_le_of_eq4 (a := 0) (b := 0) (c := 0) (d := 0)
      (A := 0) (B := 0) (C := 0) (D := 0) (by ring) (by simp) (by simp) (by simp) (by simp) (by linarith)
