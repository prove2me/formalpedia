-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerF.backwardRatio
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T16:29:41.49954+00:00
-- url     : https://prove2.me/submissions/fad50d9b-ab22-4baa-96ec-43c4167b74d8

import Mathlib
open MeasureTheory Filter Set
open scoped Topology ENNReal
set_option autoImplicit false


/-- Translate the forward ratio, then invert its strictly positive limit. -/
theorem solution (H : ℝ → ℝ) (a h : ℝ)
    (hp : ∀ x, 0 ≤ x → 0 < H x)
    (hR : Tendsto (fun x => H (x+h)/H x) atTop (nhds (Real.exp (-a*h)))) :
    Tendsto (fun x => H (x-h)/H x) atTop (nhds (Real.exp (a*h))) := by
  have ht : Tendsto (fun x : ℝ => x-h) atTop atTop := by
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-h) tendsto_id
  have hl := (hR.comp ht).inv₀ (Real.exp_ne_zero _)
  rw [← Real.exp_neg] at hl
  have he : -( -a*h) = a*h := by ring
  rw [he] at hl
  apply hl.congr'
  filter_upwards [eventually_ge_atTop (max 0 h)] with x hx
  have hx0 : 0 ≤ x := le_trans (le_max_left _ _) hx
  have hx1 : 0 ≤ x-h := sub_nonneg.mpr (le_trans (le_max_right _ _) hx)
  simp only [Function.comp_apply]
  rw [sub_add_cancel, inv_div]
