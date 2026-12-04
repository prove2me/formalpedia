-- Prove2me | solution 1 for KellyRSN.PartialBalance.truncation_conditional_iff
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T12:16:28.208136+00:00
-- url     : https://prove2.me/submissions/8630fd8c-c9f3-4ab3-94fd-3c3d4f539aeb

import Mathlib
import Definitions.hex_1f.hex_5a.Def_KellyRSN_PartialBalance_IsKellyRates
import Definitions.hex_9f.hex_37.Def_KellyRSN_PartialBalance_IsEquilibriumDist
import Definitions.hex_6f.hex_47.Def_KellyRSN_PartialBalance_IsPartialBalance
import Definitions.hex_17.hex_ea.Def_KellyRSN_PartialBalance_truncRates
import Definitions.hex_6b.hex_32.Def_KellyRSN_PartialBalance_condDist

open scoped ENNReal

open KellyRSN.PartialBalance in
theorem solution
    {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (q : S → S → ℝ≥0∞) (hq : IsKellyRates q)
    (π : S → ℝ≥0∞) (hπ : IsEquilibriumDist q π)
    (A : Set S) (hA : A.Nonempty) :
    IsEquilibriumDist (truncRates q A) (condDist π A) ↔ IsPartialBalance q π A := by
  obtain ⟨hpos, hsum, -⟩ := hπ
  obtain ⟨a, ha⟩ := hA
  set Z := ∑' k : A, π k with hZ
  have hZ0 : Z ≠ 0 := by
    intro h
    have : π a = 0 := (ENNReal.tsum_eq_zero.1 h) ⟨a, ha⟩
    exact (hpos a).ne' this
  have hZtop : Z ≠ ⊤ := ne_top_of_le_ne_top (by rw [hsum]; exact ENNReal.one_ne_top)
    (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective π)
  have hinv0 : Z⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 hZtop
  have hinvtop : Z⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hZ0
  -- the balance equation for condDist at j is Z⁻¹ times (1.24) at j
  have key : ∀ j : A,
      (condDist π A j * ∑' k, truncRates q A j k = ∑' k, condDist π A k * truncRates q A k j) ↔
      (π j * ∑' k : A, q j k = ∑' k : A, π k * q k j) := by
    intro j
    simp only [condDist, truncRates, div_eq_mul_inv]
    have h1 : π j * Z⁻¹ * ∑' k : A, q j k = Z⁻¹ * (π j * ∑' k : A, q j k) := by ring
    have h2 : ∑' k : A, π k * Z⁻¹ * q k j = Z⁻¹ * ∑' k : A, π k * q k j := by
      rw [← ENNReal.tsum_mul_left]; congr 1; ext k; ring
    rw [← hZ, h1, h2]
    exact ENNReal.mul_right_inj hinv0 hinvtop
  constructor
  · rintro ⟨-, -, hb⟩ j hj
    exact (key ⟨j, hj⟩).1 (hb ⟨j, hj⟩)
  · intro h
    refine ⟨fun j => ?_, ?_, fun j => (key j).2 (h j j.2)⟩
    · exact ENNReal.div_pos_iff.2 ⟨(hpos j).ne', hZtop⟩
    · simp only [condDist, div_eq_mul_inv]
      rw [ENNReal.tsum_mul_right, ← hZ]
      exact ENNReal.mul_inv_cancel hZ0 hZtop
