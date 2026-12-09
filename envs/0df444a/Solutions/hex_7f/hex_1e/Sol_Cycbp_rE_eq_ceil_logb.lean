-- Prove2me | solution 1 for Cycbp.rE_eq_ceil_logb
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T06:52:28.758907+00:00
-- url     : https://prove2.me/submissions/fa75fa62-893a-48ad-95cf-7af105db3da0

import Definitions.hex_ab.hex_1f.Def_FMS1_Even_RE
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Floor.Ring

namespace Cycbp

/-- For `4 ≤ k` and `2 ≤ n` the truncated argument of `rE` is the integer `2n + k² − 5k`. -/
theorem rE_arg_cast {n k : ℕ} (hk : 4 ≤ k) (hn : 2 ≤ n) :
    ((2 * n + k ^ 2 - 5 * k : ℕ) : ℤ) = 2 * (n : ℤ) + (k : ℤ) ^ 2 - 5 * (k : ℤ) := by
  have h : 5 * k ≤ 2 * n + k ^ 2 := by nlinarith
  push_cast [h]
  ring

end Cycbp

open Cycbp

theorem solution (k n : ℕ) (hk : 4 ≤ k) (hn : 3 ≤ n) :
    ((rE n k : ℕ) : ℤ) =
      ⌈Real.logb ((k : ℝ) - 1) (2 * (n : ℝ) + (k : ℝ) ^ 2 - 5 * (k : ℝ))⌉ := by
  have hZ := rE_arg_cast (n := n) (k := k) hk (by omega)
  have hR : ((2 * n + k ^ 2 - 5 * k : ℕ) : ℝ) = 2 * (n : ℝ) + (k : ℝ) ^ 2 - 5 * (k : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hZ
    push_cast at this
    exact_mod_cast this
  have hB : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  have hm : 1 ≤ 2 * n + k ^ 2 - 5 * k := by
    have : 5 * k + 1 ≤ 2 * n + k ^ 2 := by nlinarith
    omega
  have hb : (1 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
    rw [hB]
    have : (4 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hnonneg : 0 ≤ Real.logb ((k - 1 : ℕ) : ℝ) ((2 * n + k ^ 2 - 5 * k : ℕ) : ℝ) :=
    Real.logb_nonneg hb (by exact_mod_cast hm)
  rw [← hR, ← hB, ← Int.natCast_ceil_eq_ceil hnonneg, Real.natCeil_logb_natCast]
  rfl
