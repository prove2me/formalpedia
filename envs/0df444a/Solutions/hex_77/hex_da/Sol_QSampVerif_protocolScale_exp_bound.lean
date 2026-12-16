-- Prove2me | solution 1 for QSampVerif.protocolScale_exp_bound
-- status  : ACCEPTED   (prove)
-- author  : @ethanlee515
-- created : 2026-12-16T15:46:32.05499+00:00
-- url     : https://prove2.me/submissions/a6a256ee-b654-40e5-8f4d-bd31f68a973e

/-
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic
import Definitions.hex_cd.hex_0f.Def_CVQC_ProtocolScale

set_option autoImplicit false

open QSampVerif

theorem solution (lam g : ℕ) : (lam + g + 1 : ℝ) ≤ Real.exp (protocolScale lam g) := by
  let d := Nat.clog 2 (g + 2)
  have hg : (g : ℝ) + 2 ≤ (2 : ℝ) ^ d := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < (2 : ℕ)) (g + 2)
  have hBase : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hd : (2 : ℝ) ^ d ≤ Real.exp d := by
    simpa only [Real.exp_one_pow] using pow_le_pow_left₀ (by norm_num) hBase d
  have hProduct := mul_nonneg (Nat.cast_nonneg (α := ℝ) lam) (Nat.cast_nonneg (α := ℝ) g)
  calc
    _ ≤ ((lam : ℝ) + 1) * (g + 2) := by nlinarith [Nat.cast_nonneg (α := ℝ) lam]
    _ ≤ Real.exp lam * Real.exp d :=
      mul_le_mul (by linarith [Real.add_one_le_exp (lam : ℝ)]) (hg.trans hd)
        (by positivity) (by positivity)
    _ ≤ Real.exp (protocolScale lam g) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      simp [protocolScale, d]
