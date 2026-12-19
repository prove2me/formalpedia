-- Prove2me | solution 1 for PriorAgnosticAgg.binRegret_fAlpha_05168_known_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T16:23:09.309653+00:00
-- url     : https://prove2.me/submissions/68775f33-2aac-47c9-b56c-92b31a0abd12

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
import Definitions.hex_70.hex_19.Def_PriorAgnosticAgg_Phi
import Theorems.hex_92.hex_d4.Thm_PriorAgnosticAgg_binRegret_le_of_certificate
import Theorems.hex_31.hex_a8.Thm_PriorAgnosticAgg_fAlpha_compl
import Theorems.hex_d6.hex_fe.Thm_PriorAgnosticAgg_knownCert_05168_g0
import Theorems.hex_94.hex_f5.Thm_PriorAgnosticAgg_knownCert_05168_g1
import Theorems.hex_c3.hex_07.Thm_PriorAgnosticAgg_knownCert_05168_g2
import Theorems.hex_1a.hex_51.Thm_PriorAgnosticAgg_knownCert_05168_g3
import Theorems.hex_74.hex_c6.Thm_PriorAgnosticAgg_knownCert_05168_g4

namespace PriorAgnosticAgg.K35

lemma fA_interior {q l : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hl0 : 0 < l) (hl1 : l < 1) :
    fAlpha 0.5168 q l = 1 / (1 + ((1 - q) / q) ^ (0.5168:ℝ) * ((1 - l) / l) ^ (0.5168:ℝ)) := by
  unfold fAlpha
  rw [if_neg (by rintro (h | h) <;> linarith [h.1, h.2]), if_neg (by rintro (h | h) <;> linarith),
    if_neg (by rintro (h | h) <;> linarith)]

lemma fA_mem (q l : ℝ) : 0 ≤ fAlpha 0.5168 q l ∧ fAlpha 0.5168 q l ≤ 1 := by
  unfold fAlpha
  split_ifs with h1 h2 h3
  · norm_num
  · norm_num
  · norm_num
  · push Not at h2 h3
    have hx : 0 ≤ ((1 - q) / q) ^ (0.5168:ℝ) * ((1 - l) / l) ^ (0.5168:ℝ) :=
      mul_nonneg (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _)
        (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _)
    constructor
    · positivity
    · rw [div_le_one (by linarith)]; linarith

lemma fA_zero_left {x : ℝ} (hx : x < 1) : fAlpha 0.5168 0 x = 0 := by
  unfold fAlpha
  rw [if_neg (by rintro (h | h) <;> linarith [h.1, h.2]), if_pos (Or.inl le_rfl)]

lemma fA_zero_right {x : ℝ} (hx : x < 1) : fAlpha 0.5168 x 0 = 0 := by
  unfold fAlpha
  rw [if_neg (by rintro (h | h) <;> linarith [h.1, h.2]), if_pos (Or.inr le_rfl)]

lemma fA_one_left {x : ℝ} (hx : 0 < x) : fAlpha 0.5168 1 x = 1 := by
  unfold fAlpha
  rw [if_neg (by rintro (h | h) <;> linarith [h.1, h.2]), if_neg (by rintro (h | h) <;> linarith),
    if_pos (Or.inl le_rfl)]

lemma fA_one_right {x : ℝ} (hx : 0 < x) : fAlpha 0.5168 x 1 = 1 := by
  unfold fAlpha
  rw [if_neg (by rintro (h | h) <;> linarith [h.1, h.2]), if_neg (by rintro (h | h) <;> linarith),
    if_pos (Or.inr le_rfl)]

/-- For small priors the slope `β = 1` works. -/
lemma small_cert (l : ℝ) (hl0 : 0 < l) (hl : l < 1 / 200) :
    ∃ β : ℝ, ∀ q : ℝ, 0 ≤ q → q ≤ 1 → (fAlpha 0.5168 q l - q) ^ 2 ≤ 0.022599 + β * (q - l) := by
  refine ⟨1, fun q hq0 hq1 => ?_⟩
  obtain ⟨F0, F1⟩ := fA_mem q l
  rcases le_total (fAlpha 0.5168 q l) q with h | h
  · nlinarith
  · rcases le_total (1 / 2) q with h2 | h2
    · nlinarith
    · have hF15 : fAlpha 0.5168 q l ≤ 1 / 15 := by
        rcases hq0.eq_or_lt with hq | hq
        · rw [← hq, fA_zero_left (by linarith)]; norm_num
        · rw [fA_interior hq (by linarith) hl0 (by linarith)]
          have hA : 1 ≤ ((1 - q) / q) ^ (0.5168:ℝ) :=
            Real.one_le_rpow (by rw [le_div_iff₀ hq]; linarith) (by norm_num)
          have hB0 : (199:ℝ) ≤ (1 - l) / l := by rw [le_div_iff₀ hl0]; linarith
          have hB1 : (199:ℝ) ^ (0.5168:ℝ) ≤ ((1 - l) / l) ^ (0.5168:ℝ) :=
            Real.rpow_le_rpow (by norm_num) hB0 (by norm_num)
          have hB2 : (199:ℝ) ^ ((1:ℝ) / 2) ≤ (199:ℝ) ^ (0.5168:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          have hB3 : (14:ℝ) ≤ (199:ℝ) ^ ((1:ℝ) / 2) := by
            rw [← Real.sqrt_eq_rpow, show (14:ℝ) = Real.sqrt (14 ^ 2) by rw [Real.sqrt_sq]; norm_num]
            exact Real.sqrt_le_sqrt (by norm_num)
          have hP : 14 ≤ ((1 - q) / q) ^ (0.5168:ℝ) * ((1 - l) / l) ^ (0.5168:ℝ) := by
            nlinarith
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]
          linarith
      nlinarith

lemma cert_half (l : ℝ) (hl0 : 0 < l) (hl : l ≤ 1 / 2) :
    ∃ β : ℝ, ∀ q : ℝ, 0 ≤ q → q ≤ 1 → (fAlpha 0.5168 q l - q) ^ 2 ≤ 0.022599 + β * (q - l) := by
  rcases lt_or_ge l (1 / 200) with h | h
  · exact small_cert l hl0 h
  rcases le_or_gt l (511 / 3200) with h0 | h0
  · exact knownCert_05168_g0 l h h0
  rcases le_or_gt l (2341 / 12800) with h1 | h1
  · exact knownCert_05168_g1 l h0.le h1
  rcases le_or_gt l (9661 / 51200) with h2 | h2
  · exact knownCert_05168_g2 l h1.le h2
  rcases le_or_gt l (1319 / 6400) with h3 | h3
  · exact knownCert_05168_g3 l h2.le h3
  · exact knownCert_05168_g4 l h3.le hl

lemma cert_all (l : ℝ) (hl0 : 0 < l) (hl1 : l < 1) :
    ∃ β : ℝ, ∀ q : ℝ, 0 ≤ q → q ≤ 1 → (fAlpha 0.5168 q l - q) ^ 2 ≤ 0.022599 + β * (q - l) := by
  rcases le_total l (1 / 2) with h | h
  · exact cert_half l hl0 h
  · obtain ⟨β, hβ⟩ := cert_half (1 - l) (by linarith) (by linarith)
    refine ⟨-β, fun q hq0 hq1 => ?_⟩
    have h1 := hβ (1 - q) (by linarith) (by linarith)
    have hc := fAlpha_compl 0.5168 (x₁ := 1 - q) (x₂ := 1 - l) ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩
    simp only [sub_sub_cancel] at hc
    rw [hc]
    calc (1 - fAlpha 0.5168 (1 - q) (1 - l) - q) ^ 2
        = (fAlpha 0.5168 (1 - q) (1 - l) - (1 - q)) ^ 2 := by ring
      _ ≤ 0.022599 + β * (1 - q - (1 - l)) := h1
      _ = 0.022599 + -β * (q - l) := by ring

/-- With known states the aggregate of the two posteriors equals `f_α(p₁₂, λ)`. -/
lemma fA_post (l p₁ p₂ : ℝ) (hl0 : 0 < l) (hl1 : l < 1) (h1 : p₁ ∈ Set.Icc (0:ℝ) 1)
    (h2 : p₂ ∈ Set.Icc (0:ℝ) 1) (hW : 0 < postW l p₁ p₂) :
    fAlpha 0.5168 p₁ p₂ = fAlpha 0.5168 (p₁ * p₂ / l / postW l p₁ p₂) l := by
  have hl' : 0 < 1 - l := by linarith
  obtain ⟨a0, a1⟩ := h1
  obtain ⟨b0, b1⟩ := h2
  unfold postW at hW ⊢
  rcases a0.eq_or_lt with ha | ha
  · subst ha
    have hb : p₂ < 1 := by
      by_contra hc; push Not at hc
      have : p₂ = 1 := le_antisymm b1 hc
      subst this; norm_num at hW
    rw [fA_zero_left hb]; simp [fA_zero_left hl1]
  rcases b0.eq_or_lt with hb | hb
  · subst hb
    have ha' : p₁ < 1 := by
      by_contra hc; push Not at hc
      have : p₁ = 1 := le_antisymm a1 hc
      subst this; norm_num at hW
    rw [fA_zero_right ha']; simp [fA_zero_left hl1]
  rcases a1.eq_or_lt with ha1 | ha1
  · subst ha1
    rw [fA_one_left hb]
    have : 1 * p₂ / l / (1 * p₂ / l + (1 - 1) * (1 - p₂) / (1 - l)) = 1 := by
      rw [sub_self, zero_mul, zero_div, add_zero]; exact div_self (by positivity)
    rw [this, fA_one_left hl0]
  rcases b1.eq_or_lt with hb1 | hb1
  · subst hb1
    rw [fA_one_right ha]
    have : p₁ * 1 / l / (p₁ * 1 / l + (1 - p₁) * (1 - 1) / (1 - l)) = 1 := by
      rw [sub_self, mul_zero, zero_div, add_zero]; exact div_self (by positivity)
    rw [this, fA_one_left hl0]
  -- interior
  have hA : 0 < p₁ * p₂ / l := by positivity
  have hB : 0 < (1 - p₁) * (1 - p₂) / (1 - l) := by
    apply div_pos (mul_pos (by linarith) (by linarith)) hl'
  set A := p₁ * p₂ / l with hAdef
  set B := (1 - p₁) * (1 - p₂) / (1 - l) with hBdef
  have hq0 : 0 < A / (A + B) := by positivity
  have hq1 : A / (A + B) < 1 := by rw [div_lt_one (by positivity)]; linarith
  rw [fA_interior ha ha1 hb hb1, fA_interior hq0 hq1 hl0 hl1]
  rw [← Real.mul_rpow (div_nonneg (by linarith) ha.le) (div_nonneg (by linarith) hb.le),
    ← Real.mul_rpow (div_nonneg (by linarith) hq0.le) (div_nonneg (by linarith) hl0.le)]
  have hXY : (1 - p₁) / p₁ * ((1 - p₂) / p₂) = (1 - A / (A + B)) / (A / (A + B)) * ((1 - l) / l) := by
    have hAB : (1 - A / (A + B)) / (A / (A + B)) = B / A := by
      field_simp; ring
    rw [hAB, hAdef, hBdef]
    field_simp
  rw [hXY]

lemma phi_le (l β : ℝ) (hl0 : 0 < l) (hl1 : l < 1)
    (hβ : ∀ q : ℝ, 0 ≤ q → q ≤ 1 → (fAlpha 0.5168 q l - q) ^ 2 ≤ 0.022599 + β * (q - l))
    (p₁ p₂ : ℝ) (h1 : p₁ ∈ Set.Icc (0:ℝ) 1) (h2 : p₂ ∈ Set.Icc (0:ℝ) 1) :
    Phi (fAlpha 0.5168) 0 1 l p₁ p₂ ≤
      0.022599 * postW l p₁ p₂ + β * (p₁ * p₂ / l - l * postW l p₁ p₂) := by
  have hl' : 0 < 1 - l := by linarith
  have hA : 0 ≤ p₁ * p₂ / l := div_nonneg (mul_nonneg h1.1 h2.1) hl0.le
  have hB : 0 ≤ (1 - p₁) * (1 - p₂) / (1 - l) :=
    div_nonneg (mul_nonneg (by linarith [h1.2]) (by linarith [h2.2])) hl'.le
  have hWe : postW l p₁ p₂ = p₁ * p₂ / l + (1 - p₁) * (1 - p₂) / (1 - l) := rfl
  have W0 : 0 ≤ postW l p₁ p₂ := by rw [hWe]; linarith
  unfold Phi
  simp only [zero_add, sub_zero, one_mul]
  rcases W0.eq_or_lt with hW0 | hWpos
  · have hA0 : p₁ * p₂ / l = 0 := by linarith
    rw [← hW0, hA0]; simp
  · have key := fA_post l p₁ p₂ hl0 hl1 h1 h2 hWpos
    rw [key]
    have hq0 : 0 ≤ p₁ * p₂ / l / postW l p₁ p₂ := div_nonneg hA W0
    have hq1 : p₁ * p₂ / l / postW l p₁ p₂ ≤ 1 := by
      rw [div_le_one hWpos, hWe]; linarith
    have := mul_le_mul_of_nonneg_left (hβ _ hq0 hq1) W0
    refine this.trans (le_of_eq ?_)
    field_simp

lemma regret_lam0 (u₁ v₁ u₂ v₂ : ℝ) : binRegret (fAlpha 0.5168) 0 1 0 u₁ v₁ u₂ v₂ = 0 := by
  have h00 : fAlpha 0.5168 0 0 = 0 := fA_zero_left (by norm_num)
  have key : ∀ s₁ s₂ : Bool, ((1 - 0) * lik u₁ s₁ * lik u₂ s₂ + 0 * lik v₁ s₁ * lik v₂ s₂) *
      (fAlpha 0.5168 (wavg ((1 - 0) * lik u₁ s₁) (0 * lik v₁ s₁) 0 1)
          (wavg ((1 - 0) * lik u₂ s₂) (0 * lik v₂ s₂) 0 1)
        - wavg ((1 - 0) * lik u₁ s₁ * lik u₂ s₂) (0 * lik v₁ s₁ * lik v₂ s₂) 0 1) ^ 2 = 0 := by
    intro s₁ s₂
    simp only [wavg, zero_mul, mul_zero, add_zero, zero_div, h00, sub_zero]
    ring
  unfold binRegret
  simp only [key, Finset.sum_const_zero]

lemma regret_lam1 (u₁ v₁ u₂ v₂ : ℝ) : binRegret (fAlpha 0.5168) 0 1 1 u₁ v₁ u₂ v₂ = 0 := by
  have h11 : fAlpha 0.5168 1 1 = 1 := fA_one_left (by norm_num)
  have key : ∀ s₁ s₂ : Bool, ((1 - 1) * lik u₁ s₁ * lik u₂ s₂ + 1 * lik v₁ s₁ * lik v₂ s₂) *
      (fAlpha 0.5168 (wavg ((1 - 1) * lik u₁ s₁) (1 * lik v₁ s₁) 0 1)
          (wavg ((1 - 1) * lik u₂ s₂) (1 * lik v₂ s₂) 0 1)
        - wavg ((1 - 1) * lik u₁ s₁ * lik u₂ s₂) (1 * lik v₁ s₁ * lik v₂ s₂) 0 1) ^ 2 = 0 := by
    intro s₁ s₂
    simp only [wavg, sub_self, zero_mul, one_mul, zero_add, mul_zero, mul_one]
    generalize lik v₁ s₁ = a
    generalize lik v₂ s₂ = b
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    rw [div_self ha, div_self hb, div_self (mul_ne_zero ha hb), h11]
    ring
  unfold binRegret
  simp only [key, Finset.sum_const_zero]

end PriorAgnosticAgg.K35

open PriorAgnosticAgg PriorAgnosticAgg.K35 in
theorem solution (lam u₁ v₁ u₂ v₂ : ℝ) (hlam : lam ∈ Set.Icc (0:ℝ) 1)
    (hu₁ : u₁ ∈ Set.Icc (0:ℝ) 1) (hv₁ : v₁ ∈ Set.Icc (0:ℝ) 1) (hu₂ : u₂ ∈ Set.Icc (0:ℝ) 1)
    (hv₂ : v₂ ∈ Set.Icc (0:ℝ) 1) :
    binRegret (fAlpha 0.5168) 0 1 lam u₁ v₁ u₂ v₂ ≤ 0.022599 := by
  rcases hlam.1.eq_or_lt with h0 | h0
  · subst h0; rw [regret_lam0]; norm_num
  rcases hlam.2.eq_or_lt with h1 | h1
  · subst h1; rw [regret_lam1]; norm_num
  obtain ⟨β, hβ⟩ := cert_all lam h0 h1
  have hl' : 0 < 1 - lam := by linarith
  refine binRegret_le_of_certificate (fAlpha 0.5168) 0 1 lam 0.022599 h0 h1
    (fun p => β + (0.022599 + β * (1 - 2 * lam)) / (lam * (1 - lam)) * (p - lam)) (fun _ => β)
    ?_ u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂
  intro p₁ hp₁ p₂ hp₂
  refine (phi_le lam β h0 h1 hβ p₁ p₂ hp₁ hp₂).trans (le_of_eq ?_)
  unfold postW
  field_simp
  ring
