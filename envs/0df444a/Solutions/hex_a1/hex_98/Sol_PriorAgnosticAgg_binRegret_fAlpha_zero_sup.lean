-- Prove2me | solution 1 for PriorAgnosticAgg.binRegret_fAlpha_zero_sup
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T16:16:58.705359+00:00
-- url     : https://prove2.me/submissions/6a7b8217-6ea7-44f2-a7cf-d77c3e75348a

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha

namespace PriorAgnosticAgg

lemma lik_nn (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) (s : Bool) : 0 ≤ lik u s := by
  cases s <;> simp [lik] <;> linarith [hu.1, hu.2]

/-- one summand: weight `P = A a₁ a₂ + B b₁ b₂`, reports and Bayes forecast as weighted averages -/
lemma term_le (θ₁ θ₂ A B a₁ b₁ a₂ b₂ : ℝ) (hθ₁ : θ₁ ∈ Set.Icc (0:ℝ) 1) (hθ₂ : θ₂ ∈ Set.Icc (0:ℝ) 1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂) :
    (A * a₁ * a₂ + B * b₁ * b₂) *
      (fAlpha 0 (wavg (A * a₁) (B * b₁) θ₁ θ₂) (wavg (A * a₂) (B * b₂) θ₁ θ₂)
        - wavg (A * a₁ * a₂) (B * b₁ * b₂) θ₁ θ₂) ^ 2
      ≤ (A * a₁ * a₂ + B * b₁ * b₂) * (1 / 4) := by
  obtain ⟨t10, t11⟩ := hθ₁; obtain ⟨t20, t21⟩ := hθ₂
  set P := A * a₁ * a₂ + B * b₁ * b₂ with hP
  have hP0 : 0 ≤ P := by positivity
  rcases eq_or_lt_of_le hP0 with hz | hpos
  · rw [← hz]; simp
  apply mul_le_mul_of_nonneg_left _ hP0
  -- Bayes forecast in [0,1]
  set Bf := wavg (A * a₁ * a₂) (B * b₁ * b₂) θ₁ θ₂ with hBf
  have hBf0 : 0 ≤ Bf := by
    simp only [hBf, wavg]; apply div_nonneg _ hpos.le; positivity
  have hBf1 : Bf ≤ 1 := by
    simp only [hBf, wavg]; rw [div_le_one hpos]
    nlinarith [mul_nonneg (mul_nonneg hA ha₁) ha₂, mul_nonneg (mul_nonneg hB hb₁) hb₂]
  set x₁ := wavg (A * a₁) (B * b₁) θ₁ θ₂ with hx₁
  set x₂ := wavg (A * a₂) (B * b₂) θ₁ θ₂ with hx₂
  have hd₁ : 0 < A * a₁ + B * b₁ := by
    rcases eq_or_lt_of_le (add_nonneg (mul_nonneg hA ha₁) (mul_nonneg hB hb₁)) with h | h
    · exfalso
      have e1 : A * a₁ = 0 := by nlinarith [mul_nonneg hA ha₁, mul_nonneg hB hb₁]
      have e2 : B * b₁ = 0 := by nlinarith [mul_nonneg hA ha₁, mul_nonneg hB hb₁]
      have : P = 0 := by rw [hP, e1, e2]; ring
      linarith
    · exact h
  have hd₂ : 0 < A * a₂ + B * b₂ := by
    rcases eq_or_lt_of_le (add_nonneg (mul_nonneg hA ha₂) (mul_nonneg hB hb₂)) with h | h
    · exfalso
      have e1 : A * a₂ = 0 := by nlinarith [mul_nonneg hA ha₂, mul_nonneg hB hb₂]
      have e2 : B * b₂ = 0 := by nlinarith [mul_nonneg hA ha₂, mul_nonneg hB hb₂]
      have : P = a₁ * (A * a₂) + b₁ * (B * b₂) := by rw [hP]; ring
      rw [e1, e2] at this; linarith
    · exact h
  -- report 0 forces Bayes 0; report 1 forces Bayes 1
  have k0 : ∀ (c₁ d₁ c₂ d₂ : ℝ), 0 ≤ c₁ → 0 ≤ d₁ → 0 ≤ c₂ → 0 ≤ d₂ →
      c₁ * θ₁ + d₁ * θ₂ = 0 → c₁ * c₂ * θ₁ + d₁ * d₂ * θ₂ = 0 := by
    intro c₁ d₁ c₂ d₂ h1 h2 h3 h4 h
    have e1 : c₁ * θ₁ = 0 := by nlinarith [mul_nonneg h1 t10, mul_nonneg h2 t20]
    have e2 : d₁ * θ₂ = 0 := by nlinarith [mul_nonneg h1 t10, mul_nonneg h2 t20]
    calc c₁ * c₂ * θ₁ + d₁ * d₂ * θ₂ = c₂ * (c₁ * θ₁) + d₂ * (d₁ * θ₂) := by ring
      _ = 0 := by rw [e1, e2]; ring
  have k1 : ∀ (c₁ d₁ c₂ d₂ : ℝ), 0 ≤ c₁ → 0 ≤ d₁ → 0 ≤ c₂ → 0 ≤ d₂ →
      c₁ * (1 - θ₁) + d₁ * (1 - θ₂) = 0 → c₁ * c₂ * (1 - θ₁) + d₁ * d₂ * (1 - θ₂) = 0 := by
    intro c₁ d₁ c₂ d₂ h1 h2 h3 h4 h
    have e1 : c₁ * (1 - θ₁) = 0 := by
      nlinarith [mul_nonneg h1 (sub_nonneg.2 t11), mul_nonneg h2 (sub_nonneg.2 t21)]
    have e2 : d₁ * (1 - θ₂) = 0 := by
      nlinarith [mul_nonneg h1 (sub_nonneg.2 t11), mul_nonneg h2 (sub_nonneg.2 t21)]
    calc c₁ * c₂ * (1 - θ₁) + d₁ * d₂ * (1 - θ₂) = c₂ * (c₁ * (1 - θ₁)) + d₂ * (d₁ * (1 - θ₂)) := by ring
      _ = 0 := by rw [e1, e2]; ring
  have hx₁0 : 0 ≤ x₁ := by simp only [hx₁, wavg]; apply div_nonneg _ hd₁.le; positivity
  have hx₂0 : 0 ≤ x₂ := by simp only [hx₂, wavg]; apply div_nonneg _ hd₂.le; positivity
  have hx₁1 : x₁ ≤ 1 := by
    simp only [hx₁, wavg]; rw [div_le_one hd₁]; nlinarith [mul_nonneg hA ha₁, mul_nonneg hB hb₁]
  have hx₂1 : x₂ ≤ 1 := by
    simp only [hx₂, wavg]; rw [div_le_one hd₂]; nlinarith [mul_nonneg hA ha₂, mul_nonneg hB hb₂]
  have z₁ : x₁ ≤ 0 → Bf = 0 := by
    intro h
    have h0 : x₁ = 0 := le_antisymm h hx₁0
    simp only [hx₁, wavg, div_eq_zero_iff, hd₁.ne', or_false] at h0
    have := k0 _ _ _ _ (mul_nonneg hA ha₁) (mul_nonneg hB hb₁) ha₂ hb₂ h0
    simp only [hBf, wavg]
    rw [this, zero_div]
  have z₂ : x₂ ≤ 0 → Bf = 0 := by
    intro h
    have h0 : x₂ = 0 := le_antisymm h hx₂0
    simp only [hx₂, wavg, div_eq_zero_iff, hd₂.ne', or_false] at h0
    have := k0 _ _ _ _ (mul_nonneg hA ha₂) (mul_nonneg hB hb₂) ha₁ hb₁ h0
    simp only [hBf, wavg]
    rw [show A * a₁ * a₂ * θ₁ + B * b₁ * b₂ * θ₂ = A * a₂ * a₁ * θ₁ + B * b₂ * b₁ * θ₂ by ring, this,
      zero_div]
  have o₁ : 1 ≤ x₁ → Bf = 1 := by
    intro h
    have h1 : x₁ = 1 := le_antisymm hx₁1 h
    simp only [hx₁, wavg] at h1
    rw [div_eq_one_iff_eq hd₁.ne'] at h1
    have h1' : A * a₁ * (1 - θ₁) + B * b₁ * (1 - θ₂) = 0 := by linarith
    have := k1 _ _ _ _ (mul_nonneg hA ha₁) (mul_nonneg hB hb₁) ha₂ hb₂ h1'
    simp only [hBf, wavg]; rw [div_eq_one_iff_eq hpos.ne']; linarith
  have o₂ : 1 ≤ x₂ → Bf = 1 := by
    intro h
    have h1 : x₂ = 1 := le_antisymm hx₂1 h
    simp only [hx₂, wavg] at h1
    rw [div_eq_one_iff_eq hd₂.ne'] at h1
    have h1' : A * a₂ * (1 - θ₁) + B * b₂ * (1 - θ₂) = 0 := by linarith
    have := k1 _ _ _ _ (mul_nonneg hA ha₂) (mul_nonneg hB hb₂) ha₁ hb₁ h1'
    simp only [hBf, wavg]; rw [div_eq_one_iff_eq hpos.ne']; linarith
  unfold fAlpha
  split_ifs with c1 c2 c3
  · nlinarith
  · rcases c2 with h | h
    · rw [z₁ h]; norm_num
    · rw [z₂ h]; norm_num
  · rcases c3 with h | h
    · rw [o₁ h]; norm_num
    · rw [o₂ h]; norm_num
  · simp only [Real.rpow_zero]; nlinarith

lemma sum_weights (lam u₁ v₁ u₂ v₂ : ℝ) :
    ∑ s₁ : Bool, ∑ s₂ : Bool, ((1 - lam) * lik u₁ s₁ * lik u₂ s₂ + lam * lik v₁ s₁ * lik v₂ s₂) = 1 := by
  simp only [Fintype.sum_bool, lik, if_true, Bool.false_eq_true, if_false]; ring

theorem binRegret_fAlpha_zero_le (θ₁ θ₂ lam u₁ v₁ u₂ v₂ : ℝ) (hθ₁ : θ₁ ∈ Set.Icc (0:ℝ) 1)
    (hθ₂ : θ₂ ∈ Set.Icc (0:ℝ) 1) (hlam : lam ∈ Set.Icc (0:ℝ) 1)
    (hu₁ : u₁ ∈ Set.Icc (0:ℝ) 1) (hv₁ : v₁ ∈ Set.Icc (0:ℝ) 1) (hu₂ : u₂ ∈ Set.Icc (0:ℝ) 1)
    (hv₂ : v₂ ∈ Set.Icc (0:ℝ) 1) :
    binRegret (fAlpha 0) θ₁ θ₂ lam u₁ v₁ u₂ v₂ ≤ 1 / 4 := by
  unfold binRegret
  calc _ ≤ ∑ s₁ : Bool, ∑ s₂ : Bool,
        ((1 - lam) * lik u₁ s₁ * lik u₂ s₂ + lam * lik v₁ s₁ * lik v₂ s₂) * (1 / 4) := by
        apply Finset.sum_le_sum; intro s₁ _; apply Finset.sum_le_sum; intro s₂ _
        exact term_le θ₁ θ₂ (1 - lam) lam _ _ _ _ hθ₁ hθ₂ (by linarith [hlam.2]) hlam.1
          (lik_nn _ hu₁ _) (lik_nn _ hv₁ _) (lik_nn _ hu₂ _) (lik_nn _ hv₂ _)
    _ = 1 / 4 := by
        simp only [← Finset.sum_mul]
        rw [sum_weights]; ring

lemma fAlpha_zero_interior (x y : ℝ) (hx : x ∈ Set.Ioo (0:ℝ) 1) (hy : y ∈ Set.Ioo (0:ℝ) 1) :
    fAlpha 0 x y = 1 / 2 := by
  unfold fAlpha
  rw [if_neg (by intro h; rcases h with h | h <;> linarith [h.1, h.2, hx.1, hx.2, hy.1, hy.2]),
    if_neg (by intro h; rcases h with h | h <;> linarith [hx.1, hy.1]),
    if_neg (by intro h; rcases h with h | h <;> linarith [hx.2, hy.2])]
  simp only [Real.rpow_zero]; norm_num

theorem binRegret_fAlpha_zero_instance (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1 / 2) :
    binRegret (fAlpha 0) 0 1 (1 / 2) u (1 - u) u (1 - u)
      = (1 - 2 * u) ^ 2 / (4 * ((1 - u) ^ 2 + u ^ 2)) := by
  unfold binRegret
  simp only [Fintype.sum_bool, lik, if_true, Bool.false_eq_true, if_false]
  have hH : wavg ((1 - 1 / 2) * u) (1 / 2 * (1 - u)) 0 1 = 1 - u := by
    unfold wavg; field_simp; ring
  have hL : wavg ((1 - 1 / 2) * (1 - u)) (1 / 2 * (1 - (1 - u))) 0 1 = u := by
    unfold wavg; field_simp; ring
  have iH : (1 - u) ∈ Set.Ioo (0:ℝ) 1 := ⟨by linarith, by linarith⟩
  have iL : u ∈ Set.Ioo (0:ℝ) 1 := ⟨hu0, by linarith⟩
  rw [hH, hL, fAlpha_zero_interior _ _ iH iH, fAlpha_zero_interior _ _ iH iL,
    fAlpha_zero_interior _ _ iL iH, fAlpha_zero_interior _ _ iL iL]
  have hD : 0 < (1 - u) ^ 2 + u ^ 2 := by positivity
  have b1 : wavg ((1 - 1 / 2) * u * u) (1 / 2 * (1 - u) * (1 - u)) 0 1
      = (1 - u) ^ 2 / ((1 - u) ^ 2 + u ^ 2) := by
    unfold wavg; rw [div_eq_div_iff (by nlinarith) hD.ne']; ring
  have b2 : wavg ((1 - 1 / 2) * u * (1 - u)) (1 / 2 * (1 - u) * (1 - (1 - u))) 0 1 = 1 / 2 := by
    unfold wavg; rw [div_eq_div_iff (by nlinarith) (by norm_num)]; ring
  have b3 : wavg ((1 - 1 / 2) * (1 - u) * u) (1 / 2 * (1 - (1 - u)) * (1 - u)) 0 1 = 1 / 2 := by
    unfold wavg; rw [div_eq_div_iff (by nlinarith) (by norm_num)]; ring
  have b4 : wavg ((1 - 1 / 2) * (1 - u) * (1 - u)) (1 / 2 * (1 - (1 - u)) * (1 - (1 - u))) 0 1
      = u ^ 2 / ((1 - u) ^ 2 + u ^ 2) := by
    unfold wavg; rw [div_eq_div_iff (by nlinarith) hD.ne']; ring
  rw [b1, b2, b3, b4]
  field_simp
  ring

theorem binRegret_fAlpha_zero_sup :
    (∀ θ₁ θ₂ lam u₁ v₁ u₂ v₂ : ℝ, θ₁ ∈ Set.Icc (0:ℝ) 1 → θ₂ ∈ Set.Icc (0:ℝ) 1 →
      lam ∈ Set.Icc (0:ℝ) 1 → u₁ ∈ Set.Icc (0:ℝ) 1 → v₁ ∈ Set.Icc (0:ℝ) 1 →
      u₂ ∈ Set.Icc (0:ℝ) 1 → v₂ ∈ Set.Icc (0:ℝ) 1 →
      binRegret (fAlpha 0) θ₁ θ₂ lam u₁ v₁ u₂ v₂ ≤ 1 / 4) ∧
    (∀ ε : ℝ, 0 < ε → ∃ u ∈ Set.Icc (0:ℝ) 1,
      1 / 4 - ε < binRegret (fAlpha 0) 0 1 (1 / 2) u (1 - u) u (1 - u)) := by
  refine ⟨fun θ₁ θ₂ lam u₁ v₁ u₂ v₂ h1 h2 h3 h4 h5 h6 h7 =>
    binRegret_fAlpha_zero_le θ₁ θ₂ lam u₁ v₁ u₂ v₂ h1 h2 h3 h4 h5 h6 h7, fun ε hε => ?_⟩
  set u := min (ε / 2) (1 / 4) with hu
  have hu0 : 0 < u := lt_min (by linarith) (by norm_num)
  have hu1 : u ≤ 1 / 4 := min_le_right _ _
  have hue : u ≤ ε / 2 := min_le_left _ _
  refine ⟨u, ⟨hu0.le, by linarith⟩, ?_⟩
  rw [binRegret_fAlpha_zero_instance u hu0 (by linarith)]
  have hD : 1 / 2 ≤ (1 - u) ^ 2 + u ^ 2 := by nlinarith [sq_nonneg (2 * u - 1)]
  rw [lt_div_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_left hD hε.le]

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    (∀ θ₁ θ₂ lam u₁ v₁ u₂ v₂ : ℝ, θ₁ ∈ Set.Icc (0:ℝ) 1 → θ₂ ∈ Set.Icc (0:ℝ) 1 →
      lam ∈ Set.Icc (0:ℝ) 1 → u₁ ∈ Set.Icc (0:ℝ) 1 → v₁ ∈ Set.Icc (0:ℝ) 1 →
      u₂ ∈ Set.Icc (0:ℝ) 1 → v₂ ∈ Set.Icc (0:ℝ) 1 →
      binRegret (fAlpha 0) θ₁ θ₂ lam u₁ v₁ u₂ v₂ ≤ 1 / 4) ∧
    (∀ ε : ℝ, 0 < ε → ∃ u ∈ Set.Icc (0:ℝ) 1,
      1 / 4 - ε < binRegret (fAlpha 0) 0 1 (1 / 2) u (1 - u) u (1 - u)) :=
  binRegret_fAlpha_zero_sup
