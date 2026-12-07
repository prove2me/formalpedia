-- Prove2me | solution 1 for QuantumLTF.Membership.Supplement.qht_hermite_position_moment
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-07T09:21:19.438082+00:00
-- url     : https://prove2.me/submissions/68fc8b7e-9eac-4dcf-ae57-2f74656ffa68

import Mathlib
import Definitions.hex_64.hex_16.Def_Section5Verified_Section5HermiteWavefunctions
import Theorems.hex_fe.hex_f8.Thm_section5_wave_sum_product_integral
import Theorems.hex_dc.hex_1d.Thm_Aux_w_53_hermite_x_mul_h1D_eq

open MeasureTheory Aux_w_53_hermite
set_option autoImplicit false

theorem solution (k : ℕ) :
    (∫ x : ℝ, x^2*(section5_hermite_wave k x)^2) = 2*(k:ℝ)+1 := by
  let c (b : Bool) : ℝ := if b then Real.sqrt (k:ℝ) else Real.sqrt ((k:ℝ)+1)
  let d (b : Bool) : ℕ := if b then k-1 else k+1
  have he (x : ℝ) : x*section5_hermite_wave k x =
      ∑ b : Bool, c b*section5_hermite_wave (d b) x := by
    have H := x_mul_h1D_eq k x
    have h : (if k = 0 then 0 else Real.sqrt (k:ℝ)*h1D (k-1) x) =
        Real.sqrt (k:ℝ)*h1D (k-1) x := by by_cases hk : k = 0 <;> simp [hk]
    rw [h] at H
    simp [Fintype.sum_bool,c,d,section5_hermite_wave]
    linear_combination Real.sqrt (phi x)*H
  have hchange : (fun x : ℝ => x^2*(section5_hermite_wave k x)^2) = fun x =>
      (∑ b : Bool, c b*section5_hermite_wave (d b) x)*
      (∑ b : Bool, c b*section5_hermite_wave (d b) x) := by
    funext x
    rw [← he]
    ring
  rw [hchange,section5_wave_sum_product_integral]
  have hneq : k-1 ≠ k+1 := by omega
  simp [Fintype.sum_bool,c,d,hneq,hneq.symm,← pow_two,Real.sq_sqrt (by positivity : 0 ≤ (k:ℝ)+1)]
  ring
