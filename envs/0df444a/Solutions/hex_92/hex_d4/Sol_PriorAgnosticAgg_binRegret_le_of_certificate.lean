-- Prove2me | solution 1 for PriorAgnosticAgg.binRegret_le_of_certificate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:53:17.133357+00:00
-- url     : https://prove2.me/submissions/ce4639be-086d-481c-a14e-84902f8e2103

import Mathlib
import Definitions.hex_70.hex_19.Def_PriorAgnosticAgg_Phi

namespace PriorAgnosticAgg

lemma term_eq (f : ℝ → ℝ → ℝ) (θ₁ θ₂ lam a₁ b₁ a₂ b₂ : ℝ) (hl0 : 0 < lam) (hl1 : lam < 1)
    (ha₁ : 0 ≤ a₁) (hb₁ : 0 ≤ b₁) (ha₂ : 0 ≤ a₂) (hb₂ : 0 ≤ b₂) :
    (a₁ * a₂ / (1 - lam) + b₁ * b₂ / lam) *
      (f (wavg a₁ b₁ θ₁ θ₂) (wavg a₂ b₂ θ₁ θ₂) - wavg (a₁ * a₂ / (1 - lam)) (b₁ * b₂ / lam) θ₁ θ₂) ^ 2 =
    (a₁ + b₁) * (a₂ + b₂) * Phi f θ₁ θ₂ lam (b₁ / (a₁ + b₁)) (b₂ / (a₂ + b₂)) := by
  have hl1' : 0 < 1 - lam := by linarith
  rcases (add_nonneg ha₁ hb₁).eq_or_lt with h1 | h1
  · have e1 : a₁ = 0 := by linarith
    have e2 : b₁ = 0 := by linarith
    subst e1 e2; simp
  rcases (add_nonneg ha₂ hb₂).eq_or_lt with h2 | h2
  · have e1 : a₂ = 0 := by linarith
    have e2 : b₂ = 0 := by linarith
    subst e1 e2; simp
  have w1 : wavg a₁ b₁ θ₁ θ₂ = θ₁ + (θ₂ - θ₁) * (b₁ / (a₁ + b₁)) := by
    unfold wavg; field_simp; ring
  have w2 : wavg a₂ b₂ θ₁ θ₂ = θ₁ + (θ₂ - θ₁) * (b₂ / (a₂ + b₂)) := by
    unfold wavg; field_simp; ring
  have hW : postW lam (b₁ / (a₁ + b₁)) (b₂ / (a₂ + b₂)) =
      (a₁ * a₂ / (1 - lam) + b₁ * b₂ / lam) / ((a₁ + b₁) * (a₂ + b₂)) := by
    unfold postW; field_simp; ring
  unfold Phi
  rw [w1, w2, hW]
  set W := a₁ * a₂ / (1 - lam) + b₁ * b₂ / lam with hWd
  rcases (show 0 ≤ W by positivity).eq_or_lt with h0 | h0
  · rw [← h0]; simp
  have e3 : b₁ / (a₁ + b₁) * (b₂ / (a₂ + b₂)) / lam / (W / ((a₁ + b₁) * (a₂ + b₂))) = b₁ * b₂ / lam / W := by
    field_simp
  rw [e3]
  have e4 : wavg (a₁ * a₂ / (1 - lam)) (b₁ * b₂ / lam) θ₁ θ₂ = θ₁ + (θ₂ - θ₁) * (b₁ * b₂ / lam / W) := by
    unfold wavg; rw [← hWd]; field_simp; rw [hWd]; field_simp; ring
  rw [e4]
  field_simp

/-- Posterior (bilinear) form of the binary-signal regret. -/
theorem binRegret_eq_posterior (f : ℝ → ℝ → ℝ) (θ₁ θ₂ lam u₁ v₁ u₂ v₂ : ℝ) (hl0 : 0 < lam) (hl1 : lam < 1)
    (hu₁ : u₁ ∈ Set.Icc (0:ℝ) 1) (hv₁ : v₁ ∈ Set.Icc (0:ℝ) 1) (hu₂ : u₂ ∈ Set.Icc (0:ℝ) 1)
    (hv₂ : v₂ ∈ Set.Icc (0:ℝ) 1) :
    binRegret f θ₁ θ₂ lam u₁ v₁ u₂ v₂ = ∑ s₁ : Bool, ∑ s₂ : Bool,
      sigM lam u₁ v₁ s₁ * sigM lam u₂ v₂ s₂ *
        Phi f θ₁ θ₂ lam (sigP lam u₁ v₁ s₁) (sigP lam u₂ v₂ s₂) := by
  unfold binRegret
  refine Finset.sum_congr rfl (fun s₁ _ => Finset.sum_congr rfl (fun s₂ _ => ?_))
  have hl : ∀ u : ℝ, u ∈ Set.Icc (0:ℝ) 1 → ∀ s, 0 ≤ lik u s := by
    intro u hu s; cases s <;> simp [lik] <;> linarith [hu.1, hu.2]
  have hl1' : (1 - lam) ≠ 0 := by linarith
  have k := term_eq f θ₁ θ₂ lam ((1 - lam) * lik u₁ s₁) (lam * lik v₁ s₁) ((1 - lam) * lik u₂ s₂)
    (lam * lik v₂ s₂) hl0 hl1 (mul_nonneg (by linarith) (hl _ hu₁ _)) (mul_nonneg hl0.le (hl _ hv₁ _))
    (mul_nonneg (by linarith) (hl _ hu₂ _)) (mul_nonneg hl0.le (hl _ hv₂ _))
  have e1 : (1 - lam) * lik u₁ s₁ * ((1 - lam) * lik u₂ s₂) / (1 - lam) = (1 - lam) * lik u₁ s₁ * lik u₂ s₂ := by
    field_simp
  have e2 : lam * lik v₁ s₁ * (lam * lik v₂ s₂) / lam = lam * lik v₁ s₁ * lik v₂ s₂ := by
    field_simp
  rw [e1, e2] at k
  rw [k]
  simp only [sigM, sigP]

lemma sigM_nonneg (lam u v : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hv : v ∈ Set.Icc (0:ℝ) 1) (s : Bool) : 0 ≤ sigM lam u v s := by
  unfold sigM; cases s <;> simp only [lik] <;> norm_num <;>
    nlinarith [hu.1, hu.2, hv.1, hv.2]

lemma sigM_sum (lam u v : ℝ) : sigM lam u v true + sigM lam u v false = 1 := by
  unfold sigM lik; simp; ring

lemma sigM_mul_sigP (lam u v : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hv : v ∈ Set.Icc (0:ℝ) 1) (s : Bool) : sigM lam u v s * sigP lam u v s = lam * lik v s := by
  have h1 : 0 ≤ (1 - lam) * lik u s := by
    cases s <;> simp only [lik] <;> norm_num <;> nlinarith [hu.1, hu.2]
  have h2 : 0 ≤ lam * lik v s := by
    cases s <;> simp only [lik] <;> norm_num <;> nlinarith [hv.1, hv.2]
  unfold sigP
  rcases (show 0 ≤ sigM lam u v s from by unfold sigM; linarith).eq_or_lt with h | h
  · rw [← h, zero_mul]; unfold sigM at h; linarith
  · field_simp

lemma sigP_mem (lam u v : ℝ) (hl0 : 0 ≤ lam) (hl1 : lam ≤ 1) (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hv : v ∈ Set.Icc (0:ℝ) 1) (s : Bool) : sigP lam u v s ∈ Set.Icc (0:ℝ) 1 := by
  have h1 : 0 ≤ (1 - lam) * lik u s := by
    cases s <;> simp only [lik] <;> norm_num <;> nlinarith [hu.1, hu.2]
  have h2 : 0 ≤ lam * lik v s := by
    cases s <;> simp only [lik] <;> norm_num <;> nlinarith [hv.1, hv.2]
  unfold sigP sigM
  constructor
  · positivity
  · rcases (add_nonneg h1 h2).eq_or_lt with h | h
    · rw [← h]; simp
    · rw [div_le_one h]; linarith

/-- Certificate principle: a pointwise affine-in-each-posterior majorant of `Φ_λ` bounds the regret. -/
theorem binRegret_le_of_certificate (f : ℝ → ℝ → ℝ) (θ₁ θ₂ lam c : ℝ) (hl0 : 0 < lam) (hl1 : lam < 1)
    (A C : ℝ → ℝ)
    (hcert : ∀ p₁ ∈ Set.Icc (0:ℝ) 1, ∀ p₂ ∈ Set.Icc (0:ℝ) 1,
      Phi f θ₁ θ₂ lam p₁ p₂ ≤ c + A p₂ * (p₁ - lam) + C p₁ * (p₂ - lam))
    (u₁ v₁ u₂ v₂ : ℝ) (hu₁ : u₁ ∈ Set.Icc (0:ℝ) 1) (hv₁ : v₁ ∈ Set.Icc (0:ℝ) 1)
    (hu₂ : u₂ ∈ Set.Icc (0:ℝ) 1) (hv₂ : v₂ ∈ Set.Icc (0:ℝ) 1) :
    binRegret f θ₁ θ₂ lam u₁ v₁ u₂ v₂ ≤ c := by
  rw [binRegret_eq_posterior f θ₁ θ₂ lam u₁ v₁ u₂ v₂ hl0 hl1 hu₁ hv₁ hu₂ hv₂]
  have hm1 := sigM_nonneg lam u₁ v₁ hl0.le hl1.le hu₁ hv₁
  have hm2 := sigM_nonneg lam u₂ v₂ hl0.le hl1.le hu₂ hv₂
  have hp1 := sigP_mem lam u₁ v₁ hl0.le hl1.le hu₁ hv₁
  have hp2 := sigP_mem lam u₂ v₂ hl0.le hl1.le hu₂ hv₂
  have key : ∀ s₁ s₂ : Bool, sigM lam u₁ v₁ s₁ * sigM lam u₂ v₂ s₂ *
      Phi f θ₁ θ₂ lam (sigP lam u₁ v₁ s₁) (sigP lam u₂ v₂ s₂) ≤
      sigM lam u₁ v₁ s₁ * sigM lam u₂ v₂ s₂ * (c + A (sigP lam u₂ v₂ s₂) * (sigP lam u₁ v₁ s₁ - lam) +
        C (sigP lam u₁ v₁ s₁) * (sigP lam u₂ v₂ s₂ - lam)) := fun s₁ s₂ =>
    mul_le_mul_of_nonneg_left (hcert _ (hp1 s₁) _ (hp2 s₂)) (mul_nonneg (hm1 s₁) (hm2 s₂))
  have S1 := sigM_sum lam u₁ v₁
  have S2 := sigM_sum lam u₂ v₂
  have P1 : sigM lam u₁ v₁ true * (sigP lam u₁ v₁ true - lam) +
      sigM lam u₁ v₁ false * (sigP lam u₁ v₁ false - lam) = 0 := by
    have a := sigM_mul_sigP lam u₁ v₁ hl0.le hl1.le hu₁ hv₁ true
    have b := sigM_mul_sigP lam u₁ v₁ hl0.le hl1.le hu₁ hv₁ false
    simp only [lik, if_true, Bool.false_eq_true, if_false] at a b
    linear_combination a + b - lam * S1
  have P2 : sigM lam u₂ v₂ true * (sigP lam u₂ v₂ true - lam) +
      sigM lam u₂ v₂ false * (sigP lam u₂ v₂ false - lam) = 0 := by
    have a := sigM_mul_sigP lam u₂ v₂ hl0.le hl1.le hu₂ hv₂ true
    have b := sigM_mul_sigP lam u₂ v₂ hl0.le hl1.le hu₂ hv₂ false
    simp only [lik, if_true, Bool.false_eq_true, if_false] at a b
    linear_combination a + b - lam * S2
  simp only [Fintype.sum_bool]
  have k1 := key true true
  have k2 := key true false
  have k3 := key false true
  have k4 := key false false
  have hsum : sigM lam u₁ v₁ true * sigM lam u₂ v₂ true * (c + A (sigP lam u₂ v₂ true) * (sigP lam u₁ v₁ true - lam) +
        C (sigP lam u₁ v₁ true) * (sigP lam u₂ v₂ true - lam)) +
      sigM lam u₁ v₁ true * sigM lam u₂ v₂ false * (c + A (sigP lam u₂ v₂ false) * (sigP lam u₁ v₁ true - lam) +
        C (sigP lam u₁ v₁ true) * (sigP lam u₂ v₂ false - lam)) +
      (sigM lam u₁ v₁ false * sigM lam u₂ v₂ true * (c + A (sigP lam u₂ v₂ true) * (sigP lam u₁ v₁ false - lam) +
        C (sigP lam u₁ v₁ false) * (sigP lam u₂ v₂ true - lam)) +
      sigM lam u₁ v₁ false * sigM lam u₂ v₂ false * (c + A (sigP lam u₂ v₂ false) * (sigP lam u₁ v₁ false - lam) +
        C (sigP lam u₁ v₁ false) * (sigP lam u₂ v₂ false - lam))) = c := by
    linear_combination c * (sigM lam u₂ v₂ true + sigM lam u₂ v₂ false) * S1 + c * S2 +
      (sigM lam u₂ v₂ true * A (sigP lam u₂ v₂ true) + sigM lam u₂ v₂ false * A (sigP lam u₂ v₂ false)) * P1 +
      (sigM lam u₁ v₁ true * C (sigP lam u₁ v₁ true) + sigM lam u₁ v₁ false * C (sigP lam u₁ v₁ false)) * P2
  linarith

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (f : ℝ → ℝ → ℝ) (θ₁ θ₂ lam c : ℝ) (hl0 : 0 < lam) (hl1 : lam < 1)
    (A C : ℝ → ℝ)
    (hcert : ∀ p₁ ∈ Set.Icc (0:ℝ) 1, ∀ p₂ ∈ Set.Icc (0:ℝ) 1,
      Phi f θ₁ θ₂ lam p₁ p₂ ≤ c + A p₂ * (p₁ - lam) + C p₁ * (p₂ - lam))
    (u₁ v₁ u₂ v₂ : ℝ) (hu₁ : u₁ ∈ Set.Icc (0:ℝ) 1) (hv₁ : v₁ ∈ Set.Icc (0:ℝ) 1)
    (hu₂ : u₂ ∈ Set.Icc (0:ℝ) 1) (hv₂ : v₂ ∈ Set.Icc (0:ℝ) 1) :
    binRegret f θ₁ θ₂ lam u₁ v₁ u₂ v₂ ≤ c :=
  binRegret_le_of_certificate f θ₁ θ₂ lam c hl0 hl1 A C hcert u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂
