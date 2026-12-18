-- Prove2me | solution 1 for PriorAgnosticAgg.bayes_logodds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:17:14.773386+00:00
-- url     : https://prove2.me/submissions/902e559f-4a7f-4ec8-9275-d5cb1cb79790

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg

/-- Eqn. (1): the Bayesian forecast in terms of the reports. -/
theorem bayes_eq1 (θ₁ θ₂ lam a₁ b₁ a₂ b₂ : ℝ) (hθ : θ₁ < θ₂) (hl0 : 0 < lam) (hl1 : lam < 1)
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) :
    wavg ((1 - lam) * a₁ * a₂) (lam * b₁ * b₂) θ₁ θ₂ =
      θ₁ + (θ₂ - θ₁) / (1 + ((1 - lam) * θ₁ + lam * θ₂ - θ₁) / (θ₂ - ((1 - lam) * θ₁ + lam * θ₂)) *
        ((θ₂ - wavg ((1 - lam) * a₁) (lam * b₁) θ₁ θ₂) / (wavg ((1 - lam) * a₁) (lam * b₁) θ₁ θ₂ - θ₁)) *
        ((θ₂ - wavg ((1 - lam) * a₂) (lam * b₂) θ₁ θ₂) / (wavg ((1 - lam) * a₂) (lam * b₂) θ₁ θ₂ - θ₁))) := by
  have hD : 0 < θ₂ - θ₁ := by linarith
  have hl1' : 0 < 1 - lam := by linarith
  have m1 : 0 < (1 - lam) * a₁ + lam * b₁ := by positivity
  have m2 : 0 < (1 - lam) * a₂ + lam * b₂ := by positivity
  have r1 : (θ₂ - wavg ((1 - lam) * a₁) (lam * b₁) θ₁ θ₂) / (wavg ((1 - lam) * a₁) (lam * b₁) θ₁ θ₂ - θ₁) =
      (1 - lam) * a₁ / (lam * b₁) := by
    unfold wavg
    rw [div_eq_div_iff (by
      rw [div_sub' (by positivity)]; apply ne_of_gt; apply div_pos _ m1; nlinarith [mul_pos (mul_pos hl0 hb₁) hD])
      (by positivity)]
    field_simp; ring
  have r2 : (θ₂ - wavg ((1 - lam) * a₂) (lam * b₂) θ₁ θ₂) / (wavg ((1 - lam) * a₂) (lam * b₂) θ₁ θ₂ - θ₁) =
      (1 - lam) * a₂ / (lam * b₂) := by
    unfold wavg
    rw [div_eq_div_iff (by
      rw [div_sub' (by positivity)]; apply ne_of_gt; apply div_pos _ m2; nlinarith [mul_pos (mul_pos hl0 hb₂) hD])
      (by positivity)]
    field_simp; ring
  have r0 : ((1 - lam) * θ₁ + lam * θ₂ - θ₁) / (θ₂ - ((1 - lam) * θ₁ + lam * θ₂)) = lam / (1 - lam) := by
    rw [div_eq_div_iff (by nlinarith) hl1'.ne']; ring
  rw [r0, r1, r2]
  unfold wavg
  field_simp
  ring

/-- Footnote 3: generalized log-odds of the Bayesian forecast add up. -/
theorem bayes_logodds (θ₁ θ₂ lam a₁ b₁ a₂ b₂ : ℝ) (hθ : θ₁ < θ₂) (hl0 : 0 < lam) (hl1 : lam < 1)
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) :
    Real.log ((wavg ((1 - lam) * a₁ * a₂) (lam * b₁ * b₂) θ₁ θ₂ - θ₁) /
        (θ₂ - wavg ((1 - lam) * a₁ * a₂) (lam * b₁ * b₂) θ₁ θ₂)) =
      Real.log ((wavg ((1 - lam) * a₁) (lam * b₁) θ₁ θ₂ - θ₁) / (θ₂ - wavg ((1 - lam) * a₁) (lam * b₁) θ₁ θ₂)) +
      Real.log ((wavg ((1 - lam) * a₂) (lam * b₂) θ₁ θ₂ - θ₁) / (θ₂ - wavg ((1 - lam) * a₂) (lam * b₂) θ₁ θ₂)) -
      Real.log (((1 - lam) * θ₁ + lam * θ₂ - θ₁) / (θ₂ - ((1 - lam) * θ₁ + lam * θ₂))) := by
  have hD : 0 < θ₂ - θ₁ := by linarith
  have hl1' : 0 < 1 - lam := by linarith
  have key : ∀ a b : ℝ, 0 < a → 0 < b → (wavg a b θ₁ θ₂ - θ₁) / (θ₂ - wavg a b θ₁ θ₂) = b / a := by
    intro a b ha hb
    unfold wavg
    have hab : 0 < a + b := by linarith
    rw [div_eq_div_iff (by
      rw [sub_div' (by positivity)]; apply ne_of_gt; apply div_pos _ hab; nlinarith [mul_pos ha hD])
      ha.ne']
    field_simp; ring
  have r0 : ((1 - lam) * θ₁ + lam * θ₂ - θ₁) / (θ₂ - ((1 - lam) * θ₁ + lam * θ₂)) = lam / (1 - lam) := by
    rw [div_eq_div_iff (by nlinarith) hl1'.ne']; ring
  rw [key _ _ (by positivity) (by positivity), key _ _ (by positivity) (by positivity),
    key _ _ (by positivity) (by positivity), r0]
  rw [Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_div (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity)]
  ring

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (θ₁ θ₂ lam a₁ b₁ a₂ b₂ : ℝ) (hθ : θ₁ < θ₂) (hl0 : 0 < lam) (hl1 : lam < 1)
    (ha₁ : 0 < a₁) (hb₁ : 0 < b₁) (ha₂ : 0 < a₂) (hb₂ : 0 < b₂) :
    Real.log ((wavg ((1 - lam) * a₁ * a₂) (lam * b₁ * b₂) θ₁ θ₂ - θ₁) /
        (θ₂ - wavg ((1 - lam) * a₁ * a₂) (lam * b₁ * b₂) θ₁ θ₂)) =
      Real.log ((wavg ((1 - lam) * a₁) (lam * b₁) θ₁ θ₂ - θ₁) / (θ₂ - wavg ((1 - lam) * a₁) (lam * b₁) θ₁ θ₂)) +
      Real.log ((wavg ((1 - lam) * a₂) (lam * b₂) θ₁ θ₂ - θ₁) / (θ₂ - wavg ((1 - lam) * a₂) (lam * b₂) θ₁ θ₂)) -
      Real.log (((1 - lam) * θ₁ + lam * θ₂ - θ₁) / (θ₂ - ((1 - lam) * θ₁ + lam * θ₂))) :=
  bayes_logodds θ₁ θ₂ lam a₁ b₁ a₂ b₂ hθ hl0 hl1 ha₁ hb₁ ha₂ hb₂
