-- Prove2me | solution 1 for KellyRSN.PartialBalance.partialBalance_iff_boundary
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T12:16:18.16216+00:00
-- url     : https://prove2.me/submissions/cc3413ce-3fb4-476f-b895-528a3267086f

import Mathlib
import Definitions.hex_1f.hex_5a.Def_KellyRSN_PartialBalance_IsKellyRates
import Definitions.hex_9f.hex_37.Def_KellyRSN_PartialBalance_IsEquilibriumDist
import Definitions.hex_6f.hex_47.Def_KellyRSN_PartialBalance_IsPartialBalance

open scoped ENNReal

open KellyRSN.PartialBalance in
theorem solution
    {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (q : S → S → ℝ≥0∞) (hq : IsKellyRates q)
    (π : S → ℝ≥0∞) (hπ : IsEquilibriumDist q π)
    (A : Set S) :
    IsPartialBalance q π A ↔
      ∀ j ∈ A, π j * ∑' k : ↥Aᶜ, q j k = ∑' k : ↥Aᶜ, π k * q k j := by
  obtain ⟨-, hsum, hbal⟩ := hπ
  have hfin : ∀ j, π j ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top (by rw [hsum]; exact ENNReal.one_ne_top) (ENNReal.le_tsum j)
  have hsplit : ∀ j, π j * ∑' k : A, q j k + π j * ∑' k : ↥Aᶜ, q j k
      = ∑' k : A, π k * q k j + ∑' k : ↥Aᶜ, π k * q k j := by
    intro j
    rw [← mul_add, ENNReal.summable.tsum_add_tsum_compl (f := fun k => q j k) ENNReal.summable,
      ENNReal.summable.tsum_add_tsum_compl (f := fun k => π k * q k j) ENNReal.summable]
    exact hbal j
  have hAfin : ∀ j, π j * ∑' k : A, q j k ≠ ⊤ := fun j =>
    ENNReal.mul_ne_top (hfin j) (ne_top_of_le_ne_top (hq.2.1 j)
      (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective (fun k => q j k)))
  have hCfin : ∀ j, π j * ∑' k : ↥Aᶜ, q j k ≠ ⊤ := fun j =>
    ENNReal.mul_ne_top (hfin j) (ne_top_of_le_ne_top (hq.2.1 j)
      (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective (fun k => q j k)))
  constructor
  · intro h j hj
    have e := hsplit j
    have hf := hAfin j
    rw [h j hj] at e hf
    exact (ENNReal.add_right_inj hf).1 e
  · intro h j hj
    have e := hsplit j
    rw [h j hj] at e
    exact (ENNReal.add_left_inj (by rw [← h j hj]; exact hCfin j)).1 e
