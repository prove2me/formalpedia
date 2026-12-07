-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.actual_spliced_cemetery_ray
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T16:51:58.641846+00:00
-- url     : https://prove2.me/submissions/66a885c8-f238-40c6-9eb0-3730a80fe621

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution (V : Time → Mass) (X : Time → ℝ)
    (L L₀ ζ : Mass) (Z : Bool)
    (hCl : L₀ = if Z then L else ⊤)
    (hPre : ∀ t : Time, (t : Mass) < L → V t ≠ ⊤)
    (hPost : ∀ t : Time, L ≤ (t : Mass) → V t = if Z then 0 else ⊤)
    (hζ : 0 < ζ) :
    let W (t : Time) :=
      if L₀ < (t : Mass) then
        if ((t - L₀.toNNReal : Time) : Mass) < ζ then (X (t-L₀.toNNReal),0)
        else ((0,1) : ℝ × ℝ)
      else if V t = ⊤ then (0,1) else ((V t).toReal,0)
    let C := if Z then L + ζ else L
    (∀ t : Time, (W t).2 ≠ 0 ↔ C ≤ (t : Mass)) ∧
    ∀ t : Time, C ≤ (t : Mass) → W t = (0,1) := by
  let W (t : Time) :=
    if L₀ < (t : Mass) then
      if ((t - L₀.toNNReal : Time) : Mass) < ζ then (X (t-L₀.toNNReal),0)
      else ((0,1) : ℝ × ℝ)
    else if V t = ⊤ then (0,1) else ((V t).toReal,0)
  let C := if Z then L + ζ else L
  have H (t : Time) : W t = if (t : Mass) < C then ((W t).1,0) else (0,1) := by
    cases hZ : Z with
    | false =>
      have hc : C = L := by simp [C,hZ]
      have h₀ : L₀ = ⊤ := by simp [hCl,hZ]
      by_cases h : (t : Mass) < L
      · simp [W,hc,h,h₀,hPre t h]
      · simp [W,hc,h,h₀,hPost t (le_of_not_gt h),hZ]
    | true =>
      have hc : C = L + ζ := by simp [C,hZ]
      have h₀ : L₀ = L := by simp [hCl,hZ]
      by_cases hl : L < (t : Mass)
      · have hb : L ≠ ⊤ := hl.ne_top
        have hSub : (((t - L.toNNReal : Time) : Mass) < ζ) ↔ (t : Mass) < L + ζ := by
          rw [ENNReal.coe_sub,ENNReal.coe_toNNReal hb]
          exact (ENNReal.addLECancellable_iff_ne.mpr hb).tsub_lt_iff_left hl.le
        have hW : W t = if ((t - L.toNNReal : Time) : Mass) < ζ then (X (t-L.toNNReal),0)
            else (0,1) := by
          simp only [W,h₀,if_pos hl]
        rw [hW]
        by_cases h : (t : Mass) < C
        · have htt := hSub.mpr (hc ▸ h)
          simp only [if_pos h,if_pos htt]
        · have htt : ¬ ((t - L.toNNReal : Time) : Mass) < ζ := fun hh => h (hc.symm ▸ hSub.mp hh)
          simp only [if_neg h,if_neg htt]
      · have hlt : (t : Mass) < C := by
          rw [hc]
          by_cases hLt : L = ⊤
          · simp [hLt]
          · exact (le_of_not_gt hl).trans_lt (ENNReal.lt_add_right hLt hζ.ne')
        have hV : V t ≠ ⊤ := by
          by_cases htv : (t : Mass) < L
          · exact hPre t htv
          · simp [hPost t (le_of_not_gt htv),hZ]
        simp [W,h₀,hl,hlt,hV]
  constructor
  · intro t
    change (W t).2 ≠ 0 ↔ C ≤ (t : Mass)
    conv_lhs => rw [H t]
    by_cases h : (t : Mass) < C
    · simp [h,not_le_of_gt h]
    · simp [h,le_of_not_gt h]
  · intro t ht
    exact (H t).trans (if_neg (not_lt_of_ge ht))

