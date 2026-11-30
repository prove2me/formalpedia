-- Prove2me | solution 1 for FoundationsML.MultiClass.adaboost_margin_bound_uniform_edge_simplification
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:49:51.828231+00:00
-- url     : https://prove2.me/submissions/d2f0268a-c8a6-4e75-9aca-43b1804321da

import Mathlib

open Finset in
theorem solution (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1 / 2) :
    (∀ (T : ℕ) (ε : Fin T → ℝ) (θ : ℝ), (∀ t, 0 ≤ ε t ∧ ε t ≤ 1 / 2 - γ) → -1 ≤ θ → θ ≤ 2 * γ →
      2 ^ T * ∏ t, Real.sqrt (ε t ^ (1 - θ) * (1 - ε t) ^ (1 + θ)) ≤
        Real.sqrt ((1 - 2 * γ) ^ (1 - θ) * (1 + 2 * γ) ^ (1 + θ)) ^ T) ∧
    (∀ θ : ℝ, θ ≤ γ → (1 - 2 * γ) ^ (1 - θ) * (1 + 2 * γ) ^ (1 + θ) < 1) ∧
    (∃ ε : Fin 1 → ℝ, (∀ t, 0 ≤ ε t ∧ ε t ≤ 1 / 2 - γ) ∧
      Real.sqrt ((1 - 2 * γ) ^ (1 - 1 : ℝ) * (1 + 2 * γ) ^ (1 + 1 : ℝ)) ^ 1 <
        2 ^ 1 * ∏ t, Real.sqrt (ε t ^ (1 - 1 : ℝ) * (1 - ε t) ^ (1 + 1 : ℝ))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro T ε θ hε hθ1 hθ2
    set c : ℝ := 1 / 2 - γ with hc
    have hc0 : 0 < c := by rw [hc]; linarith
    have hc1 : c < 1 := by rw [hc]; linarith
    set a : ℝ := 1 - θ with ha
    set b : ℝ := 1 + θ with hb
    have ha0 : 0 ≤ a := by rw [ha]; linarith
    have hb0 : 0 ≤ b := by rw [hb]; linarith
    -- pointwise comparison
    have key : ∀ e : ℝ, 0 ≤ e → e ≤ c → e ^ a * (1 - e) ^ b ≤ c ^ a * (1 - c) ^ b := by
      intro e he0 hec
      set x := e / c with hx
      set y := (1 - e) / (1 - c) with hy
      have hx0 : 0 ≤ x := by positivity
      have hy0 : 0 ≤ y := div_nonneg (by linarith) (by linarith)
      have hamgm := Real.geom_mean_le_arith_mean2_weighted (w₁ := a / 2) (w₂ := b / 2)
        (p₁ := x) (p₂ := y) (by positivity) (by positivity) hx0 hy0 (by rw [ha, hb]; ring)
      have hlin : a / 2 * x + b / 2 * y ≤ 1 := by
        have h1c : 0 < 1 - c := by linarith
        have hb' : b = 2 - a := by rw [ha, hb]; ring
        have h1 : 0 ≤ (c - e) * (a - 2 * c) := by
          apply mul_nonneg (by linarith)
          rw [ha, hc]; linarith
        rw [hx, hy, hb', show a / 2 * (e / c) + (2 - a) / 2 * ((1 - e) / (1 - c)) =
          (a * e * (1 - c) + (2 - a) * (1 - e) * c) / (2 * c * (1 - c)) by field_simp,
          div_le_one (by positivity)]
        nlinarith
      have hxy : x ^ a * y ^ b ≤ 1 := by
        have h2 : x ^ a * y ^ b = (x ^ (a / 2) * y ^ (b / 2)) ^ 2 := by
          rw [mul_pow, ← Real.rpow_natCast (x ^ (a / 2)), ← Real.rpow_natCast (y ^ (b / 2)),
            ← Real.rpow_mul hx0, ← Real.rpow_mul hy0]
          norm_num
        rw [h2]
        have h3 : 0 ≤ x ^ (a / 2) * y ^ (b / 2) := by positivity
        nlinarith
      have he : e = c * x := by rw [hx]; field_simp
      have he' : 1 - e = (1 - c) * y := by rw [hy]; field_simp [show (1 - c) ≠ 0 by linarith]
      rw [he', he, Real.mul_rpow hc0.le hx0, Real.mul_rpow (by linarith) hy0]
      have : 0 ≤ c ^ a * (1 - c) ^ b := by
        have : 0 ≤ 1 - c := by linarith
        positivity
      calc c ^ a * x ^ a * ((1 - c) ^ b * y ^ b) = (c ^ a * (1 - c) ^ b) * (x ^ a * y ^ b) := by ring
        _ ≤ (c ^ a * (1 - c) ^ b) * 1 := by gcongr
        _ = _ := by ring
    have hK : (1 - 2 * γ) ^ a * (1 + 2 * γ) ^ b = 4 * (c ^ a * (1 - c) ^ b) := by
      have e1 : 1 - 2 * γ = 2 * c := by rw [hc]; ring
      have e2 : 1 + 2 * γ = 2 * (1 - c) := by rw [hc]; ring
      rw [e1, e2, Real.mul_rpow (by norm_num) hc0.le, Real.mul_rpow (by norm_num) (by linarith)]
      have : (2 : ℝ) ^ a * 2 ^ b = 4 := by
        rw [← Real.rpow_add (by norm_num), ha, hb]; norm_num
      calc 2 ^ a * c ^ a * (2 ^ b * (1 - c) ^ b) = (2 ^ a * 2 ^ b) * (c ^ a * (1 - c) ^ b) := by ring
        _ = _ := by rw [this]
    have hpt : ∀ t, 2 * Real.sqrt (ε t ^ a * (1 - ε t) ^ b) ≤
        Real.sqrt ((1 - 2 * γ) ^ a * (1 + 2 * γ) ^ b) := by
      intro t
      have h4 : Real.sqrt (4 * (c ^ a * (1 - c) ^ b)) = 2 * Real.sqrt (c ^ a * (1 - c) ^ b) := by
        rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      rw [hK, h4]
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (key _ (hε t).1 (hε t).2)) (by norm_num)
    calc (2 : ℝ) ^ T * ∏ t, Real.sqrt (ε t ^ a * (1 - ε t) ^ b)
        = ∏ t : Fin T, (2 * Real.sqrt (ε t ^ a * (1 - ε t) ^ b)) := by
          rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
      _ ≤ ∏ _t : Fin T, Real.sqrt ((1 - 2 * γ) ^ a * (1 + 2 * γ) ^ b) :=
          prod_le_prod (fun t _ => by positivity) (fun t _ => hpt t)
      _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]
  · intro θ hθ
    set u : ℝ := 2 * γ with hu
    have hu0 : 0 < u := by rw [hu]; linarith
    have hu1 : u < 1 := by rw [hu]; linarith
    have habs : |u| < 1 := by rw [abs_lt]; constructor <;> linarith
    have habs2 : |u ^ 2| < 1 := by
      rw [abs_of_nonneg (by positivity)]; nlinarith
    -- p(γ) < 0 via series
    have hS1 := Real.hasSum_pow_div_log_of_abs_lt_one habs2
    have hS2 := Real.hasSum_log_sub_log_of_abs_lt_one habs
    have hp : HasSum (fun n : ℕ => u ^ (2 * n + 2) / (2 * n + 1) - u ^ (2 * n + 2) / (n + 1))
        (Real.log (1 - u) + Real.log (1 + u) + γ * (Real.log (1 + u) - Real.log (1 - u))) := by
      have hlog : Real.log (1 - u) + Real.log (1 + u) = Real.log (1 - u ^ 2) := by
        rw [← Real.log_mul (by linarith) (by linarith)]; ring_nf
      have h2 := hS2.mul_left γ
      have h3 := h2.sub hS1
      rw [hlog, show Real.log (1 - u ^ 2) + γ * (Real.log (1 + u) - Real.log (1 - u)) =
        γ * (Real.log (1 + u) - Real.log (1 - u)) - -Real.log (1 - u ^ 2) by ring]
      have hf : (fun n : ℕ => u ^ (2 * n + 2) / (2 * n + 1) - u ^ (2 * n + 2) / (n + 1)) =
          (fun b : ℕ => γ * (2 * (1 / (2 * (b : ℝ) + 1)) * u ^ (2 * b + 1)) -
            (u ^ 2) ^ (b + 1) / ((b : ℝ) + 1)) := by
        funext n
        have : γ = u / 2 := by rw [hu]; ring
        rw [this]
        have hn : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
        field_simp
        ring
      rw [hf]
      exact h3
    have hneg : Real.log (1 - u) + Real.log (1 + u) + γ * (Real.log (1 + u) - Real.log (1 - u)) < 0 := by
      refine hasSum_lt (f := fun n : ℕ => u ^ (2 * n + 2) / (2 * n + 1) - u ^ (2 * n + 2) / (n + 1))
        (g := fun _ => (0 : ℝ)) (i := 1) ?_ ?_ hp hasSum_zero
      · intro n
        show _ ≤ (0 : ℝ)
        rw [sub_nonpos]
        apply div_le_div_of_nonneg_left (by positivity) (by positivity)
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        linarith
      · norm_num
        have : 0 < u ^ 4 := by positivity
        linarith
    have hl : Real.log (1 - u) ≤ Real.log (1 + u) :=
      Real.log_le_log (by linarith) (by linarith)
    rw [Real.rpow_def_of_pos (by linarith), Real.rpow_def_of_pos (by linarith), ← Real.exp_add,
      Real.exp_lt_one_iff]
    nlinarith
  · refine ⟨fun _ => 0, fun _ => ⟨le_rfl, by linarith⟩, ?_⟩
    simp only [sub_self, Real.rpow_zero, one_mul, sub_zero, Real.one_rpow, mul_one, pow_one,
      prod_const, card_univ, Fintype.card_fin]
    rw [show (1 + 1 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, Real.sqrt_sq (by linarith)]
    norm_num
    linarith
