-- Prove2me | solution 1 for HodgeComputer.EightPlaneConfiguration.F_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @karlmpac
-- created : 2026-12-11T11:37:42.558965+00:00
-- url     : https://prove2.me/submissions/96630984-691d-4d51-9dd7-01614ae234b8

import Definitions.hex_68.hex_34.Def_HodgeComputerEightPlaneConfiguration
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

noncomputable section

open HodgeComputer HodgeComputer.EightPlaneConfiguration

theorem solution : F ≠ 0 := by
  intro h
  have hev := congrArg (MvPolynomial.eval (![1, 0, 0, 0, 0, 0] : Fin 6 → ℂ)) h
  unfold HodgeComputer.EightPlaneConfiguration.F at hev
  simp only [map_add, map_mul, map_pow, map_ofNat, MvPolynomial.eval_X, MvPolynomial.eval_C] at hev
  have e0 : (![1, 0, 0, 0, 0, 0] : Fin 6 → ℂ) 0 = 1 := rfl
  have e1 : (![1, 0, 0, 0, 0, 0] : Fin 6 → ℂ) 1 = 0 := rfl
  have e2 : (![1, 0, 0, 0, 0, 0] : Fin 6 → ℂ) 2 = 0 := rfl
  have e3 : (![1, 0, 0, 0, 0, 0] : Fin 6 → ℂ) 3 = 0 := rfl
  have e4 : (![1, 0, 0, 0, 0, 0] : Fin 6 → ℂ) 4 = 0 := rfl
  have e5 : (![1, 0, 0, 0, 0, 0] : Fin 6 → ℂ) 5 = 0 := rfl
  simp only [e0, e1, e2, e3, e4, e5, one_pow, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, zero_mul, mul_one, add_zero] at hev
  have hzero := hev.trans (map_zero _)
  norm_num at hzero
