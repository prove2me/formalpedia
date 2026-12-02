-- Prove2me | solution 1 for GMCPBandit.Regret.glm_loss_subgradient
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T06:57:08.282795+00:00
-- url     : https://prove2.me/submissions/b94863b2-a3b7-49c6-a984-57e54b27532b

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model

open MeasureTheory ProbabilityTheory
namespace GMCPBandit.Regret

lemma glm_dot_affine {d : ℕ} (x βs u : Fin d → ℝ) (τ : ℝ) :
    x ⬝ᵥ (βs + τ • u) = x ⬝ᵥ βs + τ * (x ⬝ᵥ u) := by
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul]

lemma glm_grad_dot {d n : ℕ} (x : Fin n → Fin d → ℝ) (c : Fin n → ℝ) (u : Fin d → ℝ) :
    (fun i => (∑ j, c j * x j i) / n) ⬝ᵥ u = (∑ j, c j * (x j ⬝ᵥ u)) / n := by
  unfold dotProduct
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => by ring))

end GMCPBandit.Regret

open GMCPBandit.Regret

theorem solution {d n : ℕ} (g : ℝ → ℝ → ℝ) (Rmax : ℝ)
    (hF : ∀ r ∈ Set.Icc (-Rmax) Rmax,
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun η => negLogDens g r η) ∧
      ConvexOn ℝ Set.univ (fun η => negLogDens g r η))
    (D : Fin n → (Fin d → ℝ) × ℝ) (hD : ∀ j, (D j).2 ∈ Set.Icc (-Rmax) Rmax)
    (βs β' : Fin d → ℝ) :
    (fun i => (∑ j, deriv (fun η => negLogDens g (D j).2 η) ((D j).1 ⬝ᵥ βs) * (D j).1 i) / n)
        ⬝ᵥ (β' - βs) ≤
      (∑ j, negLogDens g (D j).2 ((D j).1 ⬝ᵥ β')) / n -
        (∑ j, negLogDens g (D j).2 ((D j).1 ⬝ᵥ βs)) / n := by
  rw [glm_grad_dot (fun j => (D j).1), ← sub_div]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simp
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum (fun j _ => ?_)
  set F := fun η => negLogDens g (D j).2 η
  obtain ⟨hsm, hcv⟩ := hF _ (hD j)
  have hdiff : Differentiable ℝ F := hsm.differentiable (by simp)
  set a := (D j).1 ⬝ᵥ βs
  set b := (D j).1 ⬝ᵥ (β' - βs)
  have hab : (D j).1 ⬝ᵥ β' = a + b := by
    simp only [a, b, dotProduct_sub]; ring
  show deriv F a * b ≤ F ((D j).1 ⬝ᵥ β') - F a
  rw [hab]
  rcases lt_trichotomy b 0 with hb | hb | hb
  · have h := hcv.slope_le_deriv (Set.mem_univ (a + b)) (Set.mem_univ a) (by linarith)
      (hdiff a)
    rw [slope_def_field] at h
    have hpos : 0 < a - (a + b) := by linarith
    rw [div_le_iff₀ hpos] at h
    nlinarith
  · simp [hb]
  · have h := hcv.deriv_le_slope (Set.mem_univ a) (Set.mem_univ (a + b)) (by linarith)
      (hdiff a)
    rw [slope_def_field] at h
    have hpos : 0 < a + b - a := by linarith
    rw [le_div_iff₀ hpos] at h
    nlinarith
