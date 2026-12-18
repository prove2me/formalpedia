-- Prove2me | solution 1 for PriorAgnosticAgg.binRegret_eq_posterior
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:52:25.213671+00:00
-- url     : https://prove2.me/submissions/8e5c7482-c001-4e3d-ba14-a10051e4283c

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

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (f : ℝ → ℝ → ℝ) (θ₁ θ₂ lam u₁ v₁ u₂ v₂ : ℝ) (hl0 : 0 < lam) (hl1 : lam < 1)
    (hu₁ : u₁ ∈ Set.Icc (0:ℝ) 1) (hv₁ : v₁ ∈ Set.Icc (0:ℝ) 1) (hu₂ : u₂ ∈ Set.Icc (0:ℝ) 1)
    (hv₂ : v₂ ∈ Set.Icc (0:ℝ) 1) :
    binRegret f θ₁ θ₂ lam u₁ v₁ u₂ v₂ = ∑ s₁ : Bool, ∑ s₂ : Bool,
      sigM lam u₁ v₁ s₁ * sigM lam u₂ v₂ s₂ *
        Phi f θ₁ θ₂ lam (sigP lam u₁ v₁ s₁) (sigP lam u₂ v₂ s₂) :=
  binRegret_eq_posterior f θ₁ θ₂ lam u₁ v₁ u₂ v₂ hl0 hl1 hu₁ hv₁ hu₂ hv₂
