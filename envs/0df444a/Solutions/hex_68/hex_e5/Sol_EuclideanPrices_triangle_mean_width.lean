-- Prove2me | solution 1 for EuclideanPrices.triangle_mean_width
-- status  : ACCEPTED   (disprove)
-- author  : @Brian Carpenter
-- created : 2026-12-19T01:42:56.344047+00:00
-- url     : https://prove2.me/submissions/9a176953-71a4-4276-a362-084e6b1c3f32

import Mathlib
import Definitions.hex_da.hex_0f.Def_EuclideanPrices_Setup
import Definitions.hex_ef.hex_49.Def_EuclideanPrices_SpectralFlat

set_option autoImplicit false
open EuclideanPrices
attribute [local instance] Setup.instField Setup.instNormed Setup.instInner Setup.instDecEq

private noncomputable def model : Setup where
  k := ℝ
  K := ℝ
  Tensor := Unit
  W := fun s => if s.card ≤ 2 then Metric.diam (s : Set ℝ) else 0
  W_segment := by
    intro x y
    have h : ({x,y} : Finset ℝ).card ≤ 2 := by
      by_cases e : x = y <;> simp [e]
    rw [if_pos h]
    simp [Metric.diam_pair, dist_eq_norm]
  W_singleton := by intro x; simp
  Delta := fun _ _ => ()
  SpectralPoint := fun _ => Unit
  eval := fun _ _ _ => 1

theorem solution : ¬ (∀ (S : Setup) (a b c : S.K),
    S.W {a, b, c} = (‖a - b‖ + ‖b - c‖ + ‖c - a‖) / 2) := by
  intro claim
  have h := claim model (0 : ℝ) (1 : ℝ) (2 : ℝ)
  change (if ({0,1,2} : Finset ℝ).card ≤ 2 then _ else (0 : ℝ)) =
    (‖(0 : ℝ) - 1‖ + ‖(1 : ℝ) - 2‖ + ‖(2 : ℝ) - 0‖) / 2 at h
  norm_num [Real.norm_eq_abs] at h
