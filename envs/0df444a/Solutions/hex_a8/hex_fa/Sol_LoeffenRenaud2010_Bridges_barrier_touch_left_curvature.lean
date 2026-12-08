-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.barrier_touch_left_curvature
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T15:46:56.399304+00:00
-- url     : https://prove2.me/submissions/8a49dcd4-1c4c-4624-997d-7866e60012d5

import Mathlib.Analysis.Calculus.Deriv.Slope

open Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (g : ℝ → ℝ) (x C : ℝ)
    (hD : HasDerivAt g C x)
    (hTouch : ∀ᶠ t in 𝓝[<] x, g t ≤ g x) :
    0 ≤ C := by
  have H := hD.tendsto_slope.mono_left
    (nhdsWithin_mono x (show Iio x ⊆ {x}ᶜ from fun t ht => by simpa using (mem_Iio.mp ht).ne))
  apply ge_of_tendsto H
  filter_upwards [hTouch,self_mem_nhdsWithin (s := Iio x) (a := x)] with t ht ht'
  rw [slope_def_field]
  rw [div_eq_mul_inv]
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ht) (inv_nonpos.mpr (sub_nonpos.mpr ht'.le))
