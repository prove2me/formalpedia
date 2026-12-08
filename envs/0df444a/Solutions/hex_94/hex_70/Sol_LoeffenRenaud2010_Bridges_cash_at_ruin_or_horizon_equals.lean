-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.cash_at_ruin_or_horizon_equals
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T15:51:25.040409+00:00
-- url     : https://prove2.me/submissions/3609e5bf-9562-4f8f-885b-559e3880c5f9

import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Mathlib.Tactic.Linarith

open MeasureTheory Set AvramDividend.Classical
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (τ : ℝ≥0∞) (T : ℝ≥0) (hT : 0 < T) :
    let s := (min τ (T:ℝ≥0∞)).toNNReal
    paymentTimes τ ∩ {t | t < (s:ℝ) ∨ t=0} =
      paymentTimes τ ∩ Iio (T:ℝ) := by
  intro s
  have he : (s:ℝ≥0∞) = min τ (T:ℝ≥0∞) :=
    ENNReal.coe_toNNReal (ne_top_of_le_ne_top ENNReal.coe_ne_top (min_le_right _ _))
  have hs : s ≤ T := ENNReal.coe_le_coe.mp (he.trans_le (min_le_right _ _))
  ext t
  change (t ∈ paymentTimes τ ∧ (t < (s:ℝ) ∨ t=0)) ↔ (t ∈ paymentTimes τ ∧ t < (T:ℝ))
  constructor
  · rintro ⟨ht,hh|rfl⟩
    · exact ⟨ht,hh.trans_le (NNReal.coe_le_coe.mpr hs)⟩
    · exact ⟨ht,by exact_mod_cast hT⟩
  · rintro ⟨ht,hTT⟩
    refine ⟨ht,?_⟩
    change 0 ≤ t ∧ (t=0 ∨ ENNReal.ofReal t < τ) at ht
    rcases ht.2 with heq|hτ
    · exact Or.inr heq
    · left
      apply lt_of_not_ge
      intro nh
      have hh : (s:ℝ≥0∞) ≤ ENNReal.ofReal t := by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal nh
      rw [he] at hh
      have hTT' : ENNReal.ofReal t < (T:ℝ≥0∞) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast hT)).mpr hTT
      exact (lt_min hτ hTT').not_ge hh
