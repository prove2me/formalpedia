-- Prove2me | solution 1 for Kyprianou.Ch05.discountedGridLocalGapContradictionV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T21:07:13.014188+00:00
-- url     : https://prove2.me/submissions/29207309-b336-4ec8-a19f-9286c3e30c22

import Mathlib.Tactic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Theorems.hex_43.hex_da.Thm_Kyprianou_Ch05_closedNullSetOpenGapV1
import Theorems.hex_85.hex_fc.Thm_Kyprianou_Ch05_positiveGridHitsIntervalV1
import Theorems.hex_16.hex_6f.Thm_Kyprianou_Ch05_discountedHitGridThresholdV1
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false
theorem solution
    (h : ℝ → ℝ) (a δ : ℝ) (ha : 0 < a) (hδ : 0 < δ)
    (C : Set ℝ) (hc : IsClosed C) (hn : volume C = 0)
    (hC : ∀ x, a ≤ h x → |x| ∈ C)
    (hmul : ∀ x y, h x * h y ≤ h (x + y))
    (hdecay : ∀ r : ℝ, r ≠ 0 →
      ∃ k : ℕ, 0 < k ∧ h ((k : ℝ) * r) < a)
    (hgap : ∀ x : ℝ, x ≠ 0 → |x| < δ → a^2 ≤ h x → h x < a → False)
    (hnear : ∀ ε : ℝ, 0 < ε →
      ∃ r : ℝ, r ≠ 0 ∧ |r| < ε ∧ a ≤ h r) : False := by
  obtain ⟨b, c, hb, hbc, hcδ, hd⟩ :=
    Kyprianou.Ch05.closedNullSetOpenGapV1 C hc hn 0 δ hδ
  obtain ⟨r, hr, hmesh, hstart⟩ := hnear (c-b) (sub_pos.mpr hbc)
  obtain ⟨k, hk, hbefore, hlow, hhigh⟩ :=
    Kyprianou.Ch05.discountedHitGridThresholdV1 h a r ha hstart hmul (hdecay r hr)
  have hkpos : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hkr : (k : ℝ) * r ≠ 0 := mul_ne_zero hkpos.ne' hr
  have hend : δ ≤ |(k : ℝ) * r| := by
    by_contra hlt
    exact hgap _ hkr (lt_of_not_ge hlt) hlow hhigh
  rw [abs_mul, abs_of_pos hkpos] at hend
  obtain ⟨j, hj, hjk, hjl, hjr⟩ :=
    Kyprianou.Ch05.positiveGridHitsIntervalV1 b c |r| hb hbc
      (abs_pos.mpr hr) hmesh k (hcδ.le.trans hend)
  have hjC := hC _ (hbefore j hj hjk)
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg j)] at hjC
  exact (Set.disjoint_left.mp hd ⟨hjl, hjr⟩) hjC

