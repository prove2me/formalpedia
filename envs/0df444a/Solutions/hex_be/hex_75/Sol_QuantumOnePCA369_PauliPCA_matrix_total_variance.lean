-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.matrix_total_variance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:09:38.792123+00:00
-- url     : https://prove2.me/submissions/4a93b57a-f6b5-4073-9ed4-48f8ca884fe9

import Mathlib
open Matrix
namespace QuantumOnePCA369.PauliPCA.TVaux
theorem bias_variance {d : ℕ} {β : Type*} [Fintype β] (κ : β → ℝ) (hκ : ∑ b, κ b = 1)
    (Y : β → Matrix (Fin d) (Fin d) ℂ) (m : Matrix (Fin d) (Fin d) ℂ) :
    ∑ b, κ b • ((Y b - m) * (Y b - m)) =
      ∑ b, κ b • ((Y b - ∑ b', κ b' • Y b') * (Y b - ∑ b', κ b' • Y b'))
        + (∑ b', κ b' • Y b' - m) * (∑ b', κ b' • Y b' - m) := by
  set c := ∑ b', κ b' • Y b' with hc
  have e : ∀ b, κ b • ((Y b - m) * (Y b - m)) =
      κ b • ((Y b - c) * (Y b - c)) + (κ b • Y b) * (c - m) - κ b • (c * (c - m))
        + (c - m) * (κ b • Y b) - κ b • ((c - m) * c) + κ b • ((c - m) * (c - m)) := by
    intro b
    simp only [sub_mul, mul_sub, smul_sub, smul_mul_assoc, mul_smul_comm]
    abel
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, ← Finset.sum_smul, hκ, one_smul, ← hc]
  abel
theorem total_variance {d : ℕ} {α β : Type*} [Fintype α] [Fintype β] (w : α → ℝ)
    (_hw : ∑ a, w a = 1) (κ : α → β → ℝ) (hκ : ∀ a, ∑ b, κ a b = 1)
    (Y : α → β → Matrix (Fin d) (Fin d) ℂ) :
    let c : α → Matrix (Fin d) (Fin d) ℂ := fun a => ∑ b, κ a b • Y a b
    let m : Matrix (Fin d) (Fin d) ℂ := ∑ a, w a • c a
    ∑ a, w a • ∑ b, κ a b • ((Y a b - m) * (Y a b - m)) =
      ∑ a, w a • ∑ b, κ a b • ((Y a b - c a) * (Y a b - c a))
        + ∑ a, w a • ((c a - m) * (c a - m)) := by
  intro c m
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← smul_add, bias_variance (κ a) (hκ a) (Y a) m]
end QuantumOnePCA369.PauliPCA.TVaux
theorem solution :
    ∀ {d : ℕ} {α β : Type} [Fintype α] [Fintype β] (w : α → ℝ), ∑ a, w a = 1 → ∀ (κ : α → β → ℝ), (∀ a, ∑ b, κ a b = 1) → ∀ (Y : α → β → Matrix (Fin d) (Fin d) ℂ), let c : α → Matrix (Fin d) (Fin d) ℂ := fun a => ∑ b, κ a b • Y a b; let m : Matrix (Fin d) (Fin d) ℂ := ∑ a, w a • c a; ∑ a, w a • ∑ b, κ a b • ((Y a b - m) * (Y a b - m)) = ∑ a, w a • ∑ b, κ a b • ((Y a b - c a) * (Y a b - c a)) + ∑ a, w a • ((c a - m) * (c a - m)) := by
  intro d α β _ _ w hw κ hκ Y
  exact QuantumOnePCA369.PauliPCA.TVaux.total_variance w hw κ hκ Y
