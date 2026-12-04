-- Prove2me | solution 1 for KellyRSN.PartialBalance.reversal_truncation_commute_iff
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T12:25:51.438978+00:00
-- url     : https://prove2.me/submissions/35dd0717-ddb2-41b6-8022-452cccb98d68

import Mathlib
import Definitions.hex_1f.hex_5a.Def_KellyRSN_PartialBalance_IsKellyRates
import Definitions.hex_9f.hex_37.Def_KellyRSN_PartialBalance_IsEquilibriumDist
import Definitions.hex_6f.hex_47.Def_KellyRSN_PartialBalance_IsPartialBalance
import Definitions.hex_d3.hex_32.Def_KellyRSN_PartialBalance_ReversalTruncationCommute
import Definitions.hex_6b.hex_32.Def_KellyRSN_PartialBalance_condDist

open scoped ENNReal

open KellyRSN.PartialBalance in
theorem solution
    {S : Type*} [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S]
    (q : S → S → ℝ≥0∞) (hq : IsKellyRates q)
    (π : S → ℝ≥0∞) (hπ : IsEquilibriumDist q π)
    (A : Set S) (hA : A.Nonempty) :
    ReversalTruncationCommute q π A ↔ IsPartialBalance q π A := by
  obtain ⟨hpos, hsum, -⟩ := hπ
  have hπfin : ∀ j, π j ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (hsum ▸ ENNReal.le_tsum j)
  constructor
  · rintro ⟨μ, ⟨hμpos, hμsum, hμbal⟩, hrev⟩ j hj
    have hμfin : ∀ j, μ j ≠ ⊤ := fun j =>
      ne_top_of_le_ne_top ENNReal.one_ne_top (hμsum ▸ ENNReal.le_tsum j)
    set r := μ ⟨j, hj⟩ / π j with hr
    have hr0 : r ≠ 0 := ENNReal.div_pos_iff.2 ⟨(hμpos _).ne', hπfin j⟩ |>.ne'
    have hrtop : r ≠ ⊤ := ENNReal.div_ne_top (hμfin _) (hpos j).ne'
    have hμj : μ ⟨j, hj⟩ = r * π j := (ENNReal.div_mul_cancel (hpos j).ne' (hπfin j)).symm
    have hk : ∀ k : A, μ k * q k j = r * (π k * q k j) := by
      intro k
      have h := hrev ⟨j, hj⟩ k
      simp only [reversedRates, truncRates] at h
      rw [← (ENNReal.eq_div_iff (hμpos _).ne' (hμfin _)).1 h.symm, hr]
      simp only [div_eq_mul_inv]
      ring
    have hb := hμbal ⟨j, hj⟩
    simp only [truncRates, hk, hμj] at hb
    rw [ENNReal.tsum_mul_left, mul_assoc] at hb
    exact (ENNReal.mul_right_inj hr0 hrtop).1 hb
  · intro hpb
    obtain ⟨a, ha⟩ := hA
    set Z := ∑' k : A, π k with hZ
    have hZ0 : Z ≠ 0 := by
      intro h
      exact (hpos a).ne' ((ENNReal.tsum_eq_zero.1 h) ⟨a, ha⟩)
    have hZtop : Z ≠ ⊤ := ne_top_of_le_ne_top (by rw [hsum]; exact ENNReal.one_ne_top)
      (ENNReal.tsum_comp_le_tsum_of_injective Subtype.val_injective π)
    have hinv0 : Z⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 hZtop
    have hinvtop : Z⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 hZ0
    refine ⟨condDist π A, ⟨fun j => ?_, ?_, fun j => ?_⟩, fun j k => ?_⟩
    · exact ENNReal.div_pos_iff.2 ⟨(hpos j).ne', hZtop⟩
    · simp only [condDist, div_eq_mul_inv]
      rw [ENNReal.tsum_mul_right, ← hZ]
      exact ENNReal.mul_inv_cancel hZ0 hZtop
    · simp only [condDist, truncRates, div_eq_mul_inv]
      have h1 : π j * Z⁻¹ * ∑' k : A, q j k = Z⁻¹ * (π j * ∑' k : A, q j k) := by ring
      have h2 : ∑' k : A, π k * Z⁻¹ * q k j = Z⁻¹ * ∑' k : A, π k * q k j := by
        rw [← ENNReal.tsum_mul_left]; congr 1; ext k; ring
      rw [← hZ, h1, h2, hpb j j.2]
    · simp only [reversedRates, truncRates, condDist, div_eq_mul_inv]
      rw [← hZ, ENNReal.mul_inv (Or.inr hinvtop) (Or.inr hinv0), inv_inv]
      calc π k * Z⁻¹ * q k j * ((π j)⁻¹ * Z)
          = π k * q k j * (π j)⁻¹ * (Z⁻¹ * Z) := by ring
        _ = π k * q k j * (π j)⁻¹ := by rw [ENNReal.inv_mul_cancel hZ0 hZtop, mul_one]
