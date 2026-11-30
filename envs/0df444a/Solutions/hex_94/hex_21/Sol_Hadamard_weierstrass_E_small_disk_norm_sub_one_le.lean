-- Prove2me | solution 1 for Hadamard.weierstrass_E_small_disk_norm_sub_one_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T12:00:07.703857+00:00
-- url     : https://prove2.me/submissions/704ca9b4-7747-44cc-8b83-f847ac20d87b

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Integral.CircleAverage
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import Mathlib.Topology.Algebra.InfiniteSum.UniformOn
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Algebra.Polynomial.Degree.Defs
import Definitions.hex_31.hex_26.Def_FunctionsOfOneComplexVariable_EntireLog
import Definitions.hex_63.hex_d9.Def_FunctionsOfOneComplexVariable_BorelCaratheodory
import Definitions.hex_3f.hex_a7.Def_Hadamard_Basic
import Theorems.hex_d4.hex_5d.Thm_Hadamard_canonicalProductPartial_empty
import Theorems.hex_aa.hex_ae.Thm_Hadamard_canonicalProduct_at_zero
import Theorems.hex_99.hex_c0.Thm_Hadamard_logTaylor_neg_eq_neg_sum
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero

set_option autoImplicit false
open Complex Real Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
set_option linter.style.longFile 2900
open Hadamard
namespace Hadamard
theorem _root_.solution (h : ℕ) :
    ∀ z : ℂ, ‖z‖ ≤ (1 / 2 : ℝ) → ‖weierstrass_E h z - 1‖ ≤ 4 * ‖z‖ ^ (h + 1) := by
  classical
  intro z hz
  have hz_lt : ‖z‖ < 1 := lt_of_le_of_lt hz (by norm_num)
  have hne : (1 - z) ≠ 0 := by
    intro h0
    have : z = (1 : ℂ) := by
      have : (1 : ℂ) = z := sub_eq_zero.mp h0
      simpa using this.symm
    have : (1 : ℝ) ≤ (1 / 2 : ℝ) := by
      simpa [this] using hz
    linarith
  set S : ℂ := ∑ k ∈ Finset.range h, z^(k+1) / (k+1) with hS
  have hS' : logTaylor (h + 1) (-z) = -S := by
    simpa [S] using (logTaylor_neg_eq_neg_sum h z)
  set w : ℂ := S - Complex.log ((1 - z)⁻¹) with hw
  have hw_eq : w = - (Complex.log ((1 - z)⁻¹) + logTaylor (h + 1) (-z)) := by
    calc
      w = S - Complex.log ((1 - z)⁻¹) := by rfl
      _ = - (Complex.log ((1 - z)⁻¹) + (-S)) := by ring
      _ = - (Complex.log ((1 - z)⁻¹) + logTaylor (h + 1) (-z)) := by simp [hS']
  have hinv_ne : ((1 - z)⁻¹ : ℂ) ≠ 0 := inv_ne_zero hne
  have hE : weierstrass_E h z = Complex.exp w := by
    have : Complex.exp w = Complex.exp S / Complex.exp (Complex.log ((1 - z)⁻¹)) := by
      simpa [w, hw] using (Complex.exp_sub S (Complex.log ((1 - z)⁻¹)))
    calc
      weierstrass_E h z = (1 - z) * Complex.exp S := by
        simp [weierstrass_E, S]
      _ = Complex.exp S * (1 - z) := by ring
      _ = Complex.exp S / Complex.exp (Complex.log ((1 - z)⁻¹)) := by
        simp [Complex.exp_log hinv_ne, div_eq_mul_inv]
      _ = Complex.exp w := this.symm
  have hrem : ‖Complex.log ((1 - z)⁻¹) + logTaylor (h + 1) (-z)‖
      ≤ ‖z‖ ^ (h + 1) * (1 - ‖z‖)⁻¹ / (h + 1) :=
    norm_log_one_sub_inv_add_logTaylor_neg_le h hz_lt
  have hw_norm : ‖w‖ = ‖Complex.log ((1 - z)⁻¹) + logTaylor (h + 1) (-z)‖ := by
    have hnorm : ‖w‖ = ‖-(Complex.log ((1 - z)⁻¹) + logTaylor (h + 1) (-z))‖ :=
      congrArg norm hw_eq
    calc
      ‖w‖ = ‖-(Complex.log ((1 - z)⁻¹) + logTaylor (h + 1) (-z))‖ := hnorm
      _ = ‖Complex.log ((1 - z)⁻¹) + logTaylor (h + 1) (-z)‖ := by
            simpa using
              (norm_neg (Complex.log ((1 - z)⁻¹) + logTaylor (h + 1) (-z)))
  have hw_le : ‖w‖ ≤ ‖z‖ ^ (h + 1) * (1 - ‖z‖)⁻¹ / (h + 1) := by
    simpa [hw_norm] using hrem
  have hhalf_pos : (0 : ℝ) < (1 / 2 : ℝ) := by norm_num
  have hhalf_le : (1 / 2 : ℝ) ≤ 1 - ‖z‖ := by linarith
  have hpos : 0 < 1 - ‖z‖ := lt_of_lt_of_le hhalf_pos hhalf_le
  have hinv_le : (1 - ‖z‖)⁻¹ ≤ 2 := by
    have : (1 - ‖z‖)⁻¹ ≤ ((1 / 2 : ℝ))⁻¹ := (inv_le_inv₀ hpos hhalf_pos).2 hhalf_le
    simpa using this
  have hden_ge : (1 : ℝ) ≤ (h + 1 : ℝ) := by
    have : (1 : ℕ) ≤ h + 1 := Nat.succ_le_succ (Nat.zero_le h)
    exact_mod_cast this
  have hmul_nonneg : 0 ≤ ‖z‖ ^ (h + 1) * (1 - ‖z‖)⁻¹ := by
    refine mul_nonneg (pow_nonneg (norm_nonneg z) _) ?_
    exact inv_nonneg.2 (le_of_lt hpos)
  have hw_le' : ‖w‖ ≤ 2 * ‖z‖ ^ (h + 1) := by
    have hdiv : ‖z‖ ^ (h + 1) * (1 - ‖z‖)⁻¹ / (h + 1)
        ≤ ‖z‖ ^ (h + 1) * (1 - ‖z‖)⁻¹ := by
      exact div_le_self hmul_nonneg hden_ge
    have hmul : ‖z‖ ^ (h + 1) * (1 - ‖z‖)⁻¹ ≤ ‖z‖ ^ (h + 1) * 2 := by
      exact mul_le_mul_of_nonneg_left hinv_le (pow_nonneg (norm_nonneg z) _)
    have : ‖z‖ ^ (h + 1) * (1 - ‖z‖)⁻¹ / (h + 1) ≤ 2 * ‖z‖ ^ (h + 1) := by
      have : ‖z‖ ^ (h + 1) * (1 - ‖z‖)⁻¹ / (h + 1) ≤ ‖z‖ ^ (h + 1) * 2 :=
        le_trans hdiv hmul
      simpa [mul_assoc, mul_left_comm, mul_comm] using this
    exact le_trans hw_le this
  have hw_le_one : ‖w‖ ≤ 1 := by
    have hz_le_one : ‖z‖ ≤ (1 : ℝ) := le_trans hz (by norm_num)
    have hzpow_le : ‖z‖ ^ (h + 1) ≤ ‖z‖ := by
      have hmn : (1 : ℕ) ≤ h + 1 := Nat.succ_le_succ (Nat.zero_le h)
      simpa [pow_one] using
        (pow_le_pow_of_le_one (norm_nonneg z) hz_le_one (m := 1) (n := h + 1) hmn)
    have hzpow_le_half : ‖z‖ ^ (h + 1) ≤ (1 / 2 : ℝ) := le_trans hzpow_le hz
    have : 2 * ‖z‖ ^ (h + 1) ≤ (1 : ℝ) := by nlinarith
    exact le_trans hw_le' this
  have hmain : ‖weierstrass_E h z - 1‖ ≤ 2 * ‖w‖ := by
    -- `weierstrass_E h z = exp w`
    simpa [hE] using (Complex.norm_exp_sub_one_le (x := w) hw_le_one)
  -- convert the bound on `w` to a bound on `z`
  have hw_scale : 2 * ‖w‖ ≤ 2 * (2 * ‖z‖ ^ (h + 1)) :=
    mul_le_mul_of_nonneg_left hw_le' (by positivity : 0 ≤ (2 : ℝ))
  calc
    ‖weierstrass_E h z - 1‖ ≤ 2 * ‖w‖ := hmain
    _ ≤ 2 * (2 * ‖z‖ ^ (h + 1)) := hw_scale
    _ = 4 * ‖z‖ ^ (h + 1) := by ring
end Hadamard
