-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.low_mass_residual_sum
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:52:59.095858+00:00
-- url     : https://prove2.me/submissions/8885cce4-18c6-49cb-9903-022d09611806

import Mathlib
namespace QuantumOnePCA369.PauliPCA.LMaux
theorem low_mass_sum (lam p : ℝ) (L : ℕ) (hlam : 0 < lam) (hp : 0 ≤ p)
    (t r : (ℓ : ℕ) → (Fin ℓ → ZMod 2) → ℝ) (hr : ∀ ℓ s, r ℓ s ≤ t ℓ s / lam) :
    (∀ ℓ, ∑ s ∈ Finset.univ.filter (fun s => t ℓ s < p / 2 ^ ℓ), r ℓ s ≤ p / lam) ∧
    ∑ ℓ ∈ Finset.range L, ∑ s ∈ Finset.univ.filter (fun s => t ℓ s < p / 2 ^ ℓ), r ℓ s ≤
      L * p / lam := by
  have hlayer : ∀ ℓ, ∑ s ∈ Finset.univ.filter (fun s => t ℓ s < p / 2 ^ ℓ), r ℓ s ≤ p / lam := by
    intro ℓ
    have h2 : (0 : ℝ) < 2 ^ ℓ := by positivity
    calc ∑ s ∈ Finset.univ.filter (fun s => t ℓ s < p / 2 ^ ℓ), r ℓ s
        ≤ ∑ s ∈ Finset.univ.filter (fun s => t ℓ s < p / 2 ^ ℓ), p / 2 ^ ℓ / lam := by
          apply Finset.sum_le_sum
          intro s hs
          rw [Finset.mem_filter] at hs
          exact (hr ℓ s).trans (div_le_div_of_nonneg_right hs.2.le hlam.le)
      _ ≤ ∑ _s : Fin ℓ → ZMod 2, p / 2 ^ ℓ / lam :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => by positivity)
      _ = p / lam := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast
          field_simp
  refine ⟨hlayer, ?_⟩
  calc ∑ ℓ ∈ Finset.range L, ∑ s ∈ Finset.univ.filter (fun s => t ℓ s < p / 2 ^ ℓ), r ℓ s
      ≤ ∑ _ℓ ∈ Finset.range L, p / lam := Finset.sum_le_sum fun ℓ _ => hlayer ℓ
    _ = L * p / lam := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
end QuantumOnePCA369.PauliPCA.LMaux
theorem solution :
    ∀ (lam p : ℝ) (L : ℕ), 0 < lam → 0 ≤ p → ∀ (t r : (ℓ : ℕ) → (Fin ℓ → ZMod 2) → ℝ), (∀ ℓ s, r ℓ s ≤ t ℓ s / lam) → (∀ ℓ, ∑ s ∈ Finset.univ.filter (fun s => t ℓ s < p / 2 ^ ℓ), r ℓ s ≤ p / lam) ∧ ∑ ℓ ∈ Finset.range L, ∑ s ∈ Finset.univ.filter (fun s => t ℓ s < p / 2 ^ ℓ), r ℓ s ≤ L * p / lam := by
  intro lam p L hlam hp t r hr
  exact QuantumOnePCA369.PauliPCA.LMaux.low_mass_sum lam p L hlam hp t r hr
