-- Prove2me | solution 1 for Auto.aux_exponents_strictly_between_one_and_top
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T00:49:55.817868+00:00
-- url     : https://prove2.me/submissions/1fa8c5b6-5c89-4e90-9e43-44f3858ec03e

import Mathlib
set_option autoImplicit false
open MeasureTheory Set
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution{n : ℕ}
    (p : Fin n → ℝ≥0∞) (hp : ∀ i, 1 ≤ p i)
    (hsum : (∑ i, ((p i)⁻¹).toReal) = 1 / 2)
    (hlower : ∀ I : Finset (Fin n), I.Nonempty →
      (2 : ℝ) ^ I.card / (2 : ℝ) ^ (n + 1) ≤ ∑ i ∈ I, ((p i)⁻¹).toReal) :
    ∀ i, 1 < p i ∧ p i < ∞ := by
  intro i
  constructor
  · by_contra h
    push_neg at h
    have hi : p i = 1 := le_antisymm h (hp i)
    have hle : ((p i)⁻¹).toReal ≤ ∑ j, ((p j)⁻¹).toReal :=
      Finset.single_le_sum (f := fun j => ((p j)⁻¹).toReal) (fun j _ => ENNReal.toReal_nonneg)
        (Finset.mem_univ i)
    rw [hsum, hi] at hle
    norm_num at hle
  · by_contra h
    push_neg at h
    have hi : p i = ⊤ := top_le_iff.mp h
    have := hlower {i} (Finset.singleton_nonempty i)
    rw [Finset.sum_singleton, hi, Finset.card_singleton] at this
    simp at this
    have : (0 : ℝ) < 2 / 2 ^ (n + 1) := by positivity
    linarith
