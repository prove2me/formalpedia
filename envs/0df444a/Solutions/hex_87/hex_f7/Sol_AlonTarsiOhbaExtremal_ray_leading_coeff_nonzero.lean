-- Prove2me | solution 1 for AlonTarsiOhbaExtremal.ray_leading_coeff_nonzero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:51:41.724402+00:00
-- url     : https://prove2.me/submissions/477cb831-5829-42b2-80f2-9b2dfb3d4050

import Definitions.hex_cc.hex_f1.Def_AlonTarsiOhbaSharp_9NR86C
import Theorems.hex_5b.hex_a9.Thm_AlonTarsiOhbaExtremal_altBinomSum_eq_pow

open AlonTarsiOhbaExtremal

theorem solution (a b : Int) (p : Nat) (hab : a < b) :
    altBinomSum p (2 * a - b) (2 * b - a) ≠ 0 := by
  rw [altBinomSum_eq_pow]
  have hne : (2 * a - b) - (2 * b - a) ≠ 0 := by omega
  induction p with
  | zero =>
    rw [Int.pow_zero]
    decide
  | succ k ih =>
    rw [Int.pow_succ]
    intro h0
    cases Int.mul_eq_zero.mp h0 with
    | inl h => exact ih h
    | inr h => exact hne h
