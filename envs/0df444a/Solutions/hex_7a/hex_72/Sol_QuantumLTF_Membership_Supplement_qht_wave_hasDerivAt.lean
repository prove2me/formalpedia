-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_wave_hasDerivAt
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-06T17:26:30.283499+00:00
-- url     : https://prove2.me/submissions/b94e14c8-57ca-45ff-a447-1a4772a2eea5

import Mathlib
import Definitions.hex_64.hex_16.Def_Section5Verified_Section5HermiteWavefunctions
import Theorems.hex_14.hex_8a.Thm_Aux_w_53_hermite_hasDerivAt_phi
import Theorems.hex_48.hex_06.Thm_Aux_w_53_hermite_hasDerivAt_h1D
import Theorems.hex_dc.hex_1d.Thm_Aux_w_53_hermite_x_mul_h1D_eq

open Aux_w_53_hermite
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

theorem solution (k : ℕ) (x : ℝ) :
    HasDerivAt (section5_hermite_wave k)
      ((Real.sqrt (k : ℝ) * section5_hermite_wave (k-1) x -
        Real.sqrt ((k : ℝ)+1) * section5_hermite_wave (k+1) x)/2) x := by
  have hp := phi_pos x
  have hs : Real.sqrt (phi x) ≠ 0 := (Real.sqrt_pos.2 hp).ne'
  have hg : HasDerivAt (fun t => Real.sqrt (phi t)) (-x * Real.sqrt (phi x)/2) x := by
    convert (hasDerivAt_phi x).sqrt hp.ne' using 1
    field_simp
    rw [Real.sq_sqrt hp.le]
  have hr := x_mul_h1D_eq k x
  have he : h1D_deriv k x = Real.sqrt (k : ℝ) * h1D (k-1) x := by
    by_cases hk : k = 0
    · simp [h1D_deriv, hk]
    · simp [h1D_deriv, hk]
  change x * h1D k x = Real.sqrt ((k : ℝ)+1) * h1D (k+1) x + h1D_deriv k x at hr
  have hre :
      (Real.sqrt (k : ℝ) * section5_hermite_wave (k-1) x -
        Real.sqrt ((k : ℝ)+1) * section5_hermite_wave (k+1) x)/2 =
      (-x * Real.sqrt (phi x)/2) * h1D k x + Real.sqrt (phi x)*h1D_deriv k x := by
    unfold section5_hermite_wave
    have hr' := congrArg (fun t : ℝ => Real.sqrt (phi x) / 2 * t) hr
    rw [he] at hr'
    rw [he]
    linear_combination hr'
  rw [hre]
  change HasDerivAt (fun t : ℝ => Real.sqrt (phi t) * h1D k t) _ x
  exact hg.mul (hasDerivAt_h1D k x)
