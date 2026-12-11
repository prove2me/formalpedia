-- Prove2me | solution 1 for Mata2024.Bridges.reflectedOccupationPathRestart
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-10T20:51:50.64058+00:00
-- url     : https://prove2.me/submissions/21f93b15-58e0-4a90-a317-fd1d05df1723

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Theorems.hex_0d.hex_a7.Thm_Mata2024_Bridges_upperPathRealOccupationCut
import Theorems.hex_20.hex_cc.Thm_Mata2024_Bridges_boundedStoppedPathIntegral
import Mathlib
open MeasureTheory Set Filter Mata2024
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution (α C : ℝ) (hα : 0 < α) (hC : 0 ≤ C)
    (F G H : ℝ≥0→ℝ) (hF : Measurable F) (hH : Measurable H)
    (hFB : ∀ t, ‖F t‖ ≤ C) (hHB : ∀ t, ‖H t‖ ≤ C)
    (U D K T : ℝ≥0∞)
    (hBefore : ∀ t : ℝ≥0, (t:ℝ≥0∞)<U → F t=G t)
    (hNo : ¬ U<D → K=D)
    (hYes : ∀ s : ℝ≥0, U=(s:ℝ≥0∞) → U<D →
      K=(s:ℝ≥0∞)+T ∧ ∀ t, F (s+t)=H t) :
    let O (Z : ℝ≥0→ℝ) (V : ℝ≥0∞) :=
      ∫ t in Ici (0:ℝ), if (t.toNNReal:ℝ≥0∞)<V then Real.exp (-α*t)*Z t.toNNReal else 0
    O F K = O G (min U D)+(if U<D then disc α U else 0)*O H T := by
  dsimp only
  let O (Z : ℝ≥0→ℝ) (V : ℝ≥0∞) :=
    ∫ t in Ici (0:ℝ), if (t.toNNReal:ℝ≥0∞)<V then Real.exp (-α*t)*Z t.toNNReal else 0
  change O F K = O G (min U D)+(if U<D then disc α U else 0)*O H T
  by_cases h : U<D
  · have hU : U ≠ ⊤ := ne_top_of_lt h
    let s := U.toNNReal
    have hs : U=(s:ℝ≥0∞) := (ENNReal.coe_toNNReal hU).symm
    obtain ⟨he,hAfter⟩ := hYes s hs h
    have hExp : disc α U = Real.exp (-α*(s:ℝ)) := by
      rw [show (U : WithTop ℝ≥0) = (s:WithTop ℝ≥0) from hs]
      simp only [disc,WithTop.coe_ne_top,if_false,WithTop.untopD_coe]
    rw [if_pos h,min_eq_left h.le,hExp,he,hs]
    exact Mata2024.Bridges.upperPathRealOccupationCut α s T F G H
      (fun t ht => hBefore t (by rw [hs]; exact ENNReal.coe_lt_coe.mpr ht))
      hAfter
      (Mata2024.Bridges.boundedStoppedPathIntegral α C hα hC F hF hFB ((s:ℝ≥0∞)+T)).1
      (Mata2024.Bridges.boundedStoppedPathIntegral α C hα hC H hH hHB T).1
  · rw [if_neg h,hNo h,min_eq_right (not_lt.mp h),zero_mul,add_zero]
    apply setIntegral_congr_fun measurableSet_Ici
    intro t _
    change (if (t.toNNReal:ℝ≥0∞)<D then Real.exp (-α*t)*F t.toNNReal else 0) = _
    by_cases ht : (t.toNNReal:ℝ≥0∞)<D
    · simp [O,ht,hBefore _ (ht.trans_le (not_lt.mp h))]
    · simp [O,ht]
