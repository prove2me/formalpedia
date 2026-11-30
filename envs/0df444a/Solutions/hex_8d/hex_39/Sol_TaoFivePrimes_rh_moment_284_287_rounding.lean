-- Prove2me | solution 1 for TaoFivePrimes.rh_moment_284_287_rounding
-- status  : ACCEPTED   (prove)
-- author  : @Johan Mercedes
-- created : 2026-10-27T19:53:24.605889+00:00
-- url     : https://prove2.me/submissions/e0532b81-1e9b-42d3-81c6-231cbbafa709

import Definitions.hex_19.hex_c9.Def_TaoFivePrimes_RHExtendedMomentData272to303
import Definitions.hex_40.hex_66.Def_TaoFivePrimes_RHExtendedMomentCachedNumerator
import Mathlib.Tactic
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 20000
set_option Elab.async false

theorem solution : ∀ n : Fin 4,
    let j := 272+12+n.val
    let c := TaoFivePrimes_RHExtendedMomentData272to303.getD (12+n.val) 0
    c*(RHNextMomentInteger.denominator j:ℤ) ≤ 3*(10^64:ℤ)*RHNextMomentCached.numerator j ∧
    3*(10^64:ℤ)*RHNextMomentCached.numerator j < (c+1)*(RHNextMomentInteger.denominator j:ℤ) := by
  intro n
  fin_cases n <;> decide +kernel
