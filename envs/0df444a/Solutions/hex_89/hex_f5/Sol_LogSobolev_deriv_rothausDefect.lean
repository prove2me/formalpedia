-- Prove2me | solution 1 for LogSobolev.deriv_rothausDefect
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:00:34.994143+00:00
-- url     : https://prove2.me/submissions/38f255c5-4b1f-4b11-b1ef-e80233031b93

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
import Theorems.hex_6e.hex_f9.Thm_LogSobolev_differentiableAt_phi
import Theorems.hex_55.hex_84.Thm_LogSobolev_deriv_phi
import Theorems.hex_5a.hex_34.Thm_LogSobolev_rothausDefect_zero
import Theorems.hex_87.hex_df.Thm_LogSobolev_sqrtTerm_zero
import Theorems.hex_45.hex_9f.Thm_LogSobolev_deriv_sqrtTerm
attribute [local simp] LogSobolev.gPlus_zero
attribute [local simp] LogSobolev.gMinus_zero
attribute [local simp] LogSobolev.phi_zero
attribute [local simp] LogSobolev.rothausDefect_zero
attribute [local simp] LogSobolev.sqrtTerm_zero

set_option autoImplicit false
open Real Set Filter
open scoped BigOperators Topology
noncomputable section
open LogSobolev
namespace LogSobolev
theorem _root_.solution {t : ℝ} (ht : t ∈ Ioo (-1 : ℝ) 1) :
    deriv rothausDefect t = 2 * t / sqrt (1 - t^2) - (log (1 + t) - log (1 - t)) := by
  unfold rothausDefect
  have h1 : 0 < 1 - t^2 := by nlinarith [ht.1, ht.2, sq_nonneg t]
  have hd1 : DifferentiableAt ℝ (fun s => 2 - 2 * sqrt (1 - s^2)) t := by
    have h' : DifferentiableAt ℝ (fun s => 1 - s^2) t :=
      differentiableAt_const 1 |>.sub (differentiableAt_pow 2)
    exact (differentiableAt_const 2).sub (h'.sqrt h1.ne' |>.const_mul 2)
  -- Compute the derivative as difference of derivatives
  have h_deriv : deriv (fun s => 2 - 2 * sqrt (1 - s^2) - phi s) t =
      deriv (fun s => 2 - 2 * sqrt (1 - s^2)) t - deriv phi t :=
    deriv_sub hd1 (differentiableAt_phi ht)
  rw [h_deriv]
  -- deriv sqrtTerm = 2t/√(1-t²) and deriv phi = log(1+t) - log(1-t)
  have h_sqrtTerm_eq : deriv (fun s => 2 - 2 * sqrt (1 - s^2)) t = deriv sqrtTerm t := by
    have : (fun s => 2 - 2 * sqrt (1 - s^2)) = sqrtTerm := by ext s; simp only [sqrtTerm]
    rw [this]
  rw [h_sqrtTerm_eq, deriv_sqrtTerm ht, deriv_phi ht]
end LogSobolev
