-- Prove2me | solution 1 for FoundationsML.MultiClass.adaboost_mh_one_error_le_k_hamming_loss
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:18:23.216845+00:00
-- url     : https://prove2.me/submissions/97c739a8-6a52-4bbd-ac78-11aade36953d

import Mathlib

open Finset in
theorem solution (k m : ℕ) (D : Fin m → ℝ) (hD : ∀ i, 0 ≤ D i) (f : Fin m → Fin k → ℝ)
    (Y : Fin m → Finset (Fin k)) (hY : ∀ i, (Y i).Nonempty) (H1 : Fin m → Fin k)
    (hH1 : ∀ i ℓ, f i ℓ ≤ f i (H1 i)) :
    ∑ i, D i * (if H1 i ∈ Y i then 0 else 1) ≤
      k * ∑ i, D i * (((symmDiff (univ.filter (fun ℓ => 0 < f i ℓ)) (Y i)).card : ℝ) / k) := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · -- no labels: no observation can exist
    subst hk
    have : IsEmpty (Fin m) := ⟨fun i => (H1 i).elim0⟩
    simp
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [show (k:ℝ) * (D i * (((symmDiff (univ.filter (fun ℓ => 0 < f i ℓ)) (Y i)).card : ℝ) / k)) =
      D i * ((symmDiff (univ.filter (fun ℓ => 0 < f i ℓ)) (Y i)).card : ℝ) by field_simp]
  apply mul_le_mul_of_nonneg_left _ (hD i)
  split_ifs with hmem
  · positivity
  · -- the symmetric difference is nonempty
    have hne : (symmDiff (univ.filter (fun ℓ => 0 < f i ℓ)) (Y i)).Nonempty := by
      by_cases hpos : 0 < f i (H1 i)
      · refine ⟨H1 i, ?_⟩
        rw [Finset.mem_symmDiff]
        left
        exact ⟨by simp [hpos], hmem⟩
      · push Not at hpos
        obtain ⟨ℓ, hℓ⟩ := hY i
        refine ⟨ℓ, ?_⟩
        rw [Finset.mem_symmDiff]
        right
        refine ⟨hℓ, ?_⟩
        simp only [mem_filter, mem_univ, true_and, not_lt]
        exact le_trans (hH1 i ℓ) hpos
    have := hne.card_pos
    exact_mod_cast this
