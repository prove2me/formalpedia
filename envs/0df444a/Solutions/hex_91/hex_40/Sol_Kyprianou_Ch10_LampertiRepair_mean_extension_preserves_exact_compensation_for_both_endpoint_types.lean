-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.mean_extension_preserves_exact_compensation_for_both_endpoint_types
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T09:21:41.075072+00:00
-- url     : https://prove2.me/submissions/b5286980-479b-4dba-9c4b-de6b2f55b857

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Theorems.hex_5a.hex_32.Thm_Kyprianou_Ch10_LampertiRepair_mean_extension_after_zero_preserves_compensated_exponential
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false
theorem solution (H : ℝ → ℝ) (ψ a : ℝ) (L : ℝ≥0∞) (zeroEnd : Bool)
    (hH : ∀ s t, IntervalIntegrable H volume s t) (ha : 0 ≤ a)
    (hfreeze : L ≠ ⊤ → ∀ t ≥ L.toReal, H t = if zeroEnd then 1 else 0) :
    let G := fun t : ℝ => if L ≠ ⊤ ∧ zeroEnd = true ∧ L.toReal < t
      then Real.exp (ψ * (t - L.toReal)) else H t
    G a - ψ * (∫ s in (0:ℝ)..a, G s) =
      H a - ψ * (∫ s in (0:ℝ)..(min (ENNReal.ofReal a) L).toReal, H s) := by
  dsimp only
  by_cases hL : L = ⊤
  · simp [hL,ENNReal.toReal_ofReal ha]
  have hi : (min (ENNReal.ofReal a) L).toReal = min a L.toReal := by
    rw [ENNReal.toReal_min ENNReal.ofReal_ne_top hL,ENNReal.toReal_ofReal ha]
  rw [hi]
  cases hz : zeroEnd
  · simp only [hz,Bool.false_eq_true,false_and,and_false,if_false] at hfreeze ⊢
    by_cases h : a ≤ L.toReal
    · simp [min_eq_left h]
    · have hLa : L.toReal ≤ a := le_of_lt (lt_of_not_ge h)
      have hzero : (∫ s in L.toReal..a,H s) = 0 := by
        calc
          _ = ∫ s in L.toReal..a, (0:ℝ) := by
            apply intervalIntegral.integral_congr
            intro s hs
            rw [uIcc_of_le hLa] at hs
            exact hfreeze hL s hs.1
          _ = 0 := by simp
      rw [min_eq_right hLa,← intervalIntegral.integral_add_adjacent_intervals
        (hH 0 L.toReal) (hH L.toReal a),hzero,add_zero]
  · have H' := Kyprianou.Ch10.LampertiRepair.mean_extension_after_zero_preserves_compensated_exponential H ψ a L.toReal hH ha ENNReal.toReal_nonneg
      (fun s hs => by simpa [hz] using hfreeze hL s hs)
    have hG (t : ℝ) :
        (if L ≠ ⊤ ∧ L.toReal < t then Real.exp (ψ * (t - L.toReal)) else H t) =
        (if t ≤ L.toReal then H t else Real.exp (ψ * (t - L.toReal))) := by
      by_cases ht : t ≤ L.toReal
      · simp [ht,not_lt_of_ge ht]
      · simp [hL,ht,lt_of_not_ge ht]
    simp only [eq_self,true_and,hG]
    exact H'
