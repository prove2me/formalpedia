-- Prove2me | solution 1 for ChoresWMMS.per_chore_tail_identities
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:11:48.294006+00:00
-- url     : https://prove2.me/submissions/4a167000-56a1-44e0-9264-1efcc80afd8e

import Mathlib

open MeasureTheory Set

theorem solution (p : ℝ) :
    (∀ x y : ℝ, (∫ z in x..y, (if z < p then (1 : ℝ) else 0)) = max (p - x) 0 - max (p - y) 0) ∧
    (∀ b c : ℝ, b < c → b < p → min p c = max (p - b) 0 - max (p - c) 0 + b) := by
  refine ⟨fun x y => ?_, fun b c hbc hbp => ?_⟩
  · set g : ℝ → ℝ := fun z => min (z - p) 0 with hg
    have hcont : Continuous g := (continuous_id.sub continuous_const).min continuous_const
    have hanti : Antitone (fun z : ℝ => if z < p then (1 : ℝ) else 0) := by
      intro a b hab
      by_cases hb : b < p
      · simp [hb, lt_of_le_of_lt hab hb]
      · simp only [hb, if_false]; split_ifs <;> norm_num
    have key := intervalIntegral.integral_eq_sub_of_hasDeriv_right (f := g)
      (f' := fun z => if z < p then (1 : ℝ) else 0) (a := x) (b := y) hcont.continuousOn
      (fun z _ => by
        by_cases hz : z < p
        · simp only [hz, if_true]
          have h1 : HasDerivAt (fun w : ℝ => w - p) 1 z := (hasDerivAt_id z).sub_const p
          have hev : g =ᶠ[nhds z] fun w => w - p := by
            filter_upwards [Iio_mem_nhds hz] with w hw
            simp only [hg]; exact min_eq_left (by simp only [mem_Iio] at hw; linarith)
          exact (h1.congr_of_eventuallyEq hev).hasDerivWithinAt
        · simp only [hz, if_false]
          push Not at hz
          refine (hasDerivWithinAt_const z (Ioi z) (0 : ℝ)).congr (fun w hw => ?_) ?_
          · simp only [hg]; exact min_eq_right (by simp only [mem_Ioi] at hw; linarith)
          · simp only [hg]; exact min_eq_right (by linarith))
      (hanti.intervalIntegrable)
    rw [key]
    simp only [hg]
    have e1 : ∀ w : ℝ, min (w - p) 0 = -max (p - w) 0 := by
      intro w; rcases le_total w p with h | h
      · rw [min_eq_left (by linarith), max_eq_left (by linarith)]; ring
      · rw [min_eq_right (by linarith), max_eq_right (by linarith)]; ring
    rw [e1, e1]; ring
  · rcases le_or_gt p c with hpc | hpc
    · rw [min_eq_left hpc, max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    · rw [min_eq_right hpc.le, max_eq_left (by linarith), max_eq_left (by linarith)]; ring
