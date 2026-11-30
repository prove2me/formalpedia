-- Prove2me | solution 1 for LogSobolev.deriv2_phi_ge_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T14:12:08.626312+00:00
-- url     : https://prove2.me/submissions/918b1f25-7563-49bc-bc04-a007f8592da8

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
import Theorems.hex_60.hex_ee.Thm_LogSobolev_deriv2_phi

set_option autoImplicit false
open Real Set Filter
open scoped BigOperators Topology
noncomputable section
open LogSobolev
namespace LogSobolev
theorem _root_.solution {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    2 ≤ deriv (deriv phi) t := by
  rw [deriv2_phi ht]
  have h : 0 < 1 - t^2 := by nlinarith [ht.1, ht.2, sq_nonneg t]
  have h' : 1 - t^2 ≤ 1 := by nlinarith [sq_nonneg t]
  have h1 : 1 ≤ 1 / (1 - t^2) := one_le_div h |>.mpr h'
  calc 2 = 2 * 1 := by ring
    _ ≤ 2 * (1 / (1 - t^2)) := by nlinarith
    _ = 2 / (1 - t^2) := by ring
end LogSobolev
