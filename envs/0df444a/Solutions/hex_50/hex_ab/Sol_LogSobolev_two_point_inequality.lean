-- Prove2me | solution 1 for LogSobolev.two_point_inequality
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:12:27.128459+00:00
-- url     : https://prove2.me/submissions/5820e09d-26e9-4474-a846-e59a13db911f

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Definitions.hex_b1.hex_ea.Def_SLT_GaussianLSI_TwoPoint
import Theorems.hex_07.hex_13.Thm_LogSobolev_gPlus_zero
import Theorems.hex_93.hex_bf.Thm_LogSobolev_gMinus_zero
import Theorems.hex_4c.hex_34.Thm_LogSobolev_phi_zero
attribute [local simp] LogSobolev.gPlus_zero
attribute [local simp] LogSobolev.gMinus_zero
attribute [local simp] LogSobolev.phi_zero

set_option autoImplicit false
open Real Set Filter
open scoped BigOperators Topology
noncomputable section
open LogSobolev
namespace LogSobolev
theorem _root_.solution {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (a + b) / 2 * log ((a + b) / 2) - (a * log a + b * log b) / 2
    ≤ (sqrt a - sqrt b) ^ 2 / 2 := by
  have hLHS_le_zero : (a + b) / 2 * log ((a + b) / 2) - (a * log a + b * log b) / 2 ≤ 0 := by
    -- Use convexity of x*log(x) on [0, ∞)
    have hconv := Real.convexOn_mul_log
    -- For the midpoint with weights 1/2 and 1/2
    have ha_mem : a ∈ Set.Ici (0 : ℝ) := le_of_lt ha
    have hb_mem : b ∈ Set.Ici (0 : ℝ) := le_of_lt hb
    have hw1 : (0 : ℝ) ≤ 1/2 := by norm_num
    have hw2 : (0 : ℝ) ≤ 1/2 := by norm_num
    have hsum : (1/2 : ℝ) + 1/2 = 1 := by norm_num
    -- Apply convexity definition
    have hconvex := hconv.2 ha_mem hb_mem hw1 hw2 hsum
    simp only [smul_eq_mul] at hconvex
    -- hconvex : (1/2 * a + 1/2 * b) * log(1/2 * a + 1/2 * b) ≤ 1/2 * (a * log a) + 1/2 * (b * log b)
    have hmid' : 1/2 * a + 1/2 * b = (a + b) / 2 := by ring
    rw [hmid'] at hconvex
    have hrhs : 1/2 * (a * log a) + 1/2 * (b * log b) = (a * log a + b * log b) / 2 := by ring
    rw [hrhs] at hconvex
    linarith
  have hRHS_ge_zero : 0 ≤ (sqrt a - sqrt b) ^ 2 / 2 := by
    apply div_nonneg
    · exact sq_nonneg _
    · norm_num
  linarith
end LogSobolev
