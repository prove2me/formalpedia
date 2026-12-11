-- Prove2me | solution 1 for Mata2024.Bridges.finiteUnitEnvelope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T19:48:58.285473+00:00
-- url     : https://prove2.me/submissions/6e543a1e-725f-4305-9837-19a0fee4c262

import Theorems.hex_4d.hex_bc.Thm_Mata2024_Bridges_rationalRightEnvelope
import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (Y : ℝ≥0 → ℝ) (h0 : Y 0 = 0)
    (hr : ∀ t, ContinuousWithinAt Y (Ici t) t)
    (T t : ℝ≥0) (ht : t ≤ T) :
    ENNReal.ofReal (|Y t|) ≤ ∑ j ∈ Finset.range (⌊(T : ℝ)⌋₊+1),
      ⨆ r : ℚ, ENNReal.ofReal (|Y ((j : ℝ≥0)+min 1 (Real.toNNReal (r : ℝ)))-Y j|) := by
  let A (j : ℕ) := ⨆ r : ℚ, ENNReal.ofReal
    (|Y ((j : ℝ≥0)+min 1 (Real.toNNReal (r : ℝ)))-Y j|)
  have hA (j : ℕ) (u : ℝ≥0) (hl : (j : ℝ≥0) ≤ u) (hu : u ≤ (j+1 : ℝ≥0)) :
      ENNReal.ofReal (|Y u-Y j|) ≤ A j := by
    let V (t : ℝ≥0) := Y ((j : ℝ≥0)+t)-Y j
    have hV (t : ℝ≥0) : ContinuousWithinAt V (Ici t) t := by
      have hm : MapsTo (fun u : ℝ≥0 => (j : ℝ≥0)+u) (Ici t) (Ici ((j : ℝ≥0)+t)) :=
         fun _ hv => show (j : ℝ≥0)+t ≤ (j : ℝ≥0)+_ from add_le_add_right hv _
      exact ((hr ((j : ℝ≥0)+t)).comp (continuous_const.add continuous_id).continuousWithinAt hm).sub_const _
    have hv : u-(j : ℝ≥0) ≤ 1 := tsub_le_iff_right.mpr (by simpa [add_comm] using hu)
    have H := Mata2024.Bridges.rationalRightEnvelope V 1 hV (u-(j : ℝ≥0)) hv
    have he : (j : ℝ≥0) + (u-(j : ℝ≥0)) = u := by rw [add_comm,tsub_add_cancel_of_le hl]
    simpa only [V,A,he] using H
  have hb (m : ℕ) : ∀ u : ℝ≥0, u ≤ (m+1 : ℝ≥0) →
      ENNReal.ofReal (|Y u|) ≤ ∑ j ∈ Finset.range (m+1), A j := by
    induction m with
    | zero =>
      intro u hu
      simpa [h0] using hA 0 u (by simp) (by simpa using hu)
    | succ k ih =>
      intro u hu
      rw [Finset.sum_range_succ]
      by_cases hc : u ≤ (k+1 : ℝ≥0)
      · exact (ih u hc).trans (le_self_add)
      · have hk : (k.succ : ℝ≥0) ≤ u := by simpa [Nat.cast_succ] using (le_of_not_ge hc)
        have hYk := ih (k.succ : ℝ≥0) (by simp [Nat.cast_succ])
        calc
          _ ≤ ENNReal.ofReal (|Y u-Y k.succ| + |Y k.succ|) := by
            apply ENNReal.ofReal_le_ofReal
            simpa only [sub_add_cancel] using abs_add_le (Y u-Y k.succ) (Y k.succ)
          _ = ENNReal.ofReal (|Y u-Y k.succ|)+ENNReal.ofReal (|Y k.succ|) :=
            ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
          _ ≤ _ := by
            rw [add_comm]
            exact add_le_add hYk (hA k.succ u hk hu)
  apply hb
  exact ht.trans (by exact_mod_cast (Nat.lt_floor_add_one (T : ℝ)).le)
