-- Prove2me | solution 1 for Helfgott.mellin_fd_one_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-09T13:27:20.367623+00:00
-- url     : https://prove2.me/submissions/a4364fc8-6350-4aa2-a5d0-04cf488ec8f6

import Mathlib
import Definitions.hex_ec.hex_c5.Def_Helfgott_ZetaAPI

open Complex MeasureTheory Set Filter Topology Metric
open scoped Real
open Helfgott

theorem solution (delta : ℝ) :
    mellin (fδ delta) 1 = FourierTransform.fourier (fun u : ℝ => ((if 0 < u then u ^ 2 * Real.exp (-u ^ 2 / 2) else 0 : ℝ) : ℂ)) (-delta) := by
  rw [Real.fourier_real_eq_integral_exp_smul, mellin]
  set g : ℝ → ℂ := fun v => Complex.exp (↑(-2 * π * v * -delta) * Complex.I) •
    (((if 0 < v then v ^ 2 * Real.exp (-v ^ 2 / 2) else 0 : ℝ) : ℂ)) with hg
  have hR : ∫ v : ℝ, g v = ∫ v in Ioi (0:ℝ), g v :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun u hu => by
      have : ¬ 0 < u := hu
      simp [hg, this])).symm
  rw [hR]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => ?_
  simp only [hg, sub_self, Complex.cpow_zero, if_pos ht, fδ, smul_eq_mul]
  push_cast; ring_nf

