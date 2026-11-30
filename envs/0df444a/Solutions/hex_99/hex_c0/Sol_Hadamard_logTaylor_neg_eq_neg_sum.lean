-- Prove2me | solution 1 for Hadamard.logTaylor_neg_eq_neg_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T11:55:12.883888+00:00
-- url     : https://prove2.me/submissions/d403335a-bc46-4553-99f7-be7ca14f77ef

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
attribute [local simp] Hadamard.canonicalProductPartial_empty
attribute [local simp] Hadamard.canonicalProduct_at_zero

set_option autoImplicit false
open Complex Real Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
set_option linter.style.longFile 2900
open Hadamard
namespace Hadamard
theorem _root_.solution (h : ℕ) (z : ℂ) :
    logTaylor (h + 1) (-z) = -∑ k ∈ Finset.range h, z ^ (k + 1) / (k + 1) := by
  classical
  induction h with
  | zero =>
      simp [Complex.logTaylor]
  | succ h ih =>
      have hsucc : logTaylor (h + 2) (-z)
          = logTaylor (h + 1) (-z) + (-1 : ℂ) ^ (h + 2) * (-z) ^ (h + 1) / (h + 1) := by
        have hsucc_fn := logTaylor_succ (n := h + 1)
        rw [Nat.add_assoc] at hsucc_fn
        norm_num at hsucc_fn
        calc
          logTaylor (h + 2) (-z)
              =
                (logTaylor (h + 1)
                  + fun w : ℂ => (-1 : ℂ) ^ (h + 2) * w ^ (h + 1) / (h + 1)) (-z) := by
                    exact congrArg (fun f : ℂ → ℂ => f (-z)) hsucc_fn
          _ = logTaylor (h + 1) (-z) + (-1 : ℂ) ^ (h + 2) * (-z) ^ (h + 1) / (h + 1) := by
                simp
      rw [hsucc, ih]
      have hneg : -z = (-1 : ℂ) * z := by simp
      have hpow : (-z) ^ (h + 1) = (-1 : ℂ) ^ (h + 1) * z ^ (h + 1) := by
        rw [hneg]
        simpa using (mul_pow (-1 : ℂ) z (h + 1))
      have hsign : (-1 : ℂ) ^ (h + 2) * (-1 : ℂ) ^ (h + 1) = -1 := by
        have hodd : Odd (2 * h + 3) := by
          refine ⟨h + 1, by ring⟩
        calc
          (-1 : ℂ) ^ (h + 2) * (-1 : ℂ) ^ (h + 1)
              = (-1 : ℂ) ^ ((h + 2) + (h + 1)) := by
                  exact (pow_add (-1 : ℂ) (h + 2) (h + 1)).symm
          _ = (-1 : ℂ) ^ (2 * h + 3) := by ring
          _ = -1 := by
              simpa using (hodd.neg_one_pow (α := ℂ))
      have hterm : (-1 : ℂ) ^ (h + 2) * (-z) ^ (h + 1) / (h + 1) = - (z ^ (h + 1) / (h + 1)) := by
        calc
          (-1 : ℂ) ^ (h + 2) * (-z) ^ (h + 1) / (h + 1)
              = (-1 : ℂ) ^ (h + 2) * ((-1 : ℂ) ^ (h + 1) * z ^ (h + 1)) / (h + 1) := by
                  simp [hpow]
          _ = (((-1 : ℂ) ^ (h + 2) * (-1 : ℂ) ^ (h + 1)) * z ^ (h + 1)) / (h + 1) := by
                  ring
          _ = (-1 * z ^ (h + 1)) / (h + 1) := by simp [hsign]
          _ = - (z ^ (h + 1) / (h + 1)) := by
                simp [div_eq_mul_inv]
      rw [hterm]
      rw [Finset.sum_range_succ]
      ring
end Hadamard
