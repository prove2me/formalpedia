-- Prove2me | solution 1 for RefractedLevy2010.Bridges.tiltedScaleRatios
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T13:07:14.892548+00:00
-- url     : https://prove2.me/submissions/9f56ca0e-bdc1-46e2-abf9-e36149a1f4d3

import Mathlib

open Filter Set
open scoped Topology
noncomputable section

theorem solution (W : ℝ → ℝ) (p L : ℝ) (hL : 0 < L)
    (hLim : Tendsto (fun x : ℝ => Real.exp (-p*x)*W x) atTop (𝓝 L))
    (hMon : Monotone (fun x : ℝ => Real.exp (-p*x)*W x)) :
    (∀ c : ℝ, Tendsto (fun x : ℝ => W (x-c)/W x) atTop (𝓝 (Real.exp (-p*c)))) ∧
    (∀ x c : ℝ, 0 ≤ c → 0 < W x → W (x-c)/W x ≤ Real.exp (-p*c)) := by
  let F (x : ℝ) := Real.exp (-p*x)*W x
  have hR (x c : ℝ) : W (x-c)/W x = Real.exp (-p*c)*(F (x-c)/F x) := by
    by_cases hx : W x = 0
    · simp [F,hx]
    · dsimp only [F]
      rw [← mul_div_assoc,← mul_assoc,← Real.exp_add]
      have he : -p*c + -p*(x-c) = -p*x := by ring
      rw [he,mul_div_mul_left _ _ (Real.exp_pos _).ne']
  constructor
  · intro c
    have hc : Tendsto (fun x : ℝ => x-c) atTop atTop :=
      tendsto_atTop_atTop.mpr (by
        intro a; exact ⟨a+c,fun x hx => le_sub_iff_add_le.mpr hx⟩)
    have hRat := (((hLim.comp hc).div hLim hL.ne').const_mul (Real.exp (-p*c)))
    simp only [div_self hL.ne',mul_one] at hRat
    exact hRat.congr (fun x => (hR x c).symm)
  · intro x c hc hx
    simp only [hR]
    have hF : 0 < F x := mul_pos (Real.exp_pos _) hx
    exact mul_le_of_le_one_right (Real.exp_pos _).le
      ((div_le_one hF).2 (hMon (sub_le_self _ hc)))
