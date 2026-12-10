-- Prove2me | solution 1 for Mata2024.Bridges.discountedOccupationTranslate
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T17:44:35.399223+00:00
-- url     : https://prove2.me/submissions/ab3cf6e9-6897-4f9e-b006-34fec0515dc8

import Mathlib
open MeasureTheory Set
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution (α : ℝ) (s : ℝ≥0) (D : WithTop ℝ≥0) (f g : ℝ≥0 → ℝ)
    (h : ∀ u : ℝ≥0, (u:WithTop ℝ≥0)<D → f (s+u)=g u) :
    (∫ t in Ici (0:ℝ),
        if (s:WithTop ℝ≥0)≤(t.toNNReal:WithTop ℝ≥0) ∧
          (t.toNNReal:WithTop ℝ≥0)<(s:WithTop ℝ≥0)+D
        then Real.exp (-α*t)*f t.toNNReal else 0) =
      Real.exp (-α*(s:ℝ)) * (∫ u in Ici (0:ℝ),
        if (u.toNNReal:WithTop ℝ≥0)<D then Real.exp (-α*u)*g u.toNNReal else 0) := by
  let L (t : ℝ) := if (s:WithTop ℝ≥0)≤(t.toNNReal:WithTop ℝ≥0) ∧
          (t.toNNReal:WithTop ℝ≥0)<(s:WithTop ℝ≥0)+D
        then Real.exp (-α*t)*f t.toNNReal else 0
  let R (u : ℝ) := if (u.toNNReal:WithTop ℝ≥0)<D then
    Real.exp (-α*u)*g u.toNNReal else 0
  change (∫ t in Ici (0:ℝ),L t)=Real.exp (-α*(s:ℝ))*(∫ u in Ici (0:ℝ),R u)
  rw [← integral_indicator measurableSet_Ici,← integral_indicator measurableSet_Ici,
    ← integral_add_right_eq_self (indicator (Ici (0:ℝ)) L) (s:ℝ),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with u
  by_cases hu : 0≤u
  · have hs : 0≤u+(s:ℝ) := add_nonneg hu s.coe_nonneg
    simp only [indicator_of_mem (show u+(s:ℝ)∈Ici (0:ℝ) from hs),
      indicator_of_mem (show u∈Ici (0:ℝ) from hu),L,R,
      Real.toNNReal_add hu s.coe_nonneg,Real.toNNReal_coe]
    have hl : (s:WithTop ℝ≥0) ≤ ((u.toNNReal+s:ℝ≥0):WithTop ℝ≥0) := by
      exact WithTop.coe_le_coe.mpr (le_add_of_nonneg_left bot_le)
    have he : (((u.toNNReal+s:ℝ≥0):WithTop ℝ≥0)<(s:WithTop ℝ≥0)+D) ↔
        (u.toNNReal:WithTop ℝ≥0)<D := by
      induction D using WithTop.recTopCoe with
      | top =>
        rw [show (s:WithTop ℝ≥0)+(⊤:WithTop ℝ≥0) = ⊤ from add_top _]
        exact iff_of_true (WithTop.coe_lt_top _) (WithTop.coe_lt_top _)
      | coe d => simp only [← WithTop.coe_add,WithTop.coe_lt_coe]; exact
          (by simpa only [add_comm s d] using (add_lt_add_iff_right s))
    by_cases hd : (u.toNNReal:WithTop ℝ≥0)<D
    · rw [if_pos ⟨hl,he.mpr hd⟩,if_pos hd,add_comm u.toNNReal s,h _ hd,mul_add,Real.exp_add]
      ring
    · rw [if_neg (fun H => hd (he.mp H.2)),if_neg hd,mul_zero]
  · have hu' : u<0 := lt_of_not_ge hu
    rw [indicator_of_notMem (show u∉Ici (0:ℝ) from hu),mul_zero]
    by_cases hs : 0≤u+(s:ℝ)
    · rw [indicator_of_mem (show u+(s:ℝ) ∈ Ici (0:ℝ) from hs)]
      have hn : ¬ (s:WithTop ℝ≥0)≤((u+(s:ℝ)).toNNReal:WithTop ℝ≥0) := by
        rw [WithTop.coe_le_coe,← NNReal.coe_le_coe,Real.coe_toNNReal _ hs]
        linarith
      change (if (s:WithTop ℝ≥0)≤((u+(s:ℝ)).toNNReal:WithTop ℝ≥0) ∧ _ then _ else _) = _
      rw [if_neg (fun H => hn H.1)]
    · exact indicator_of_notMem hs _
