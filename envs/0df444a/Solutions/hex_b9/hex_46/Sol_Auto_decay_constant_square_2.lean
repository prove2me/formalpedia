-- Prove2me | solution 2 for Auto.decay_constant_square
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T02:00:20.095402+00:00
-- url     : https://prove2.me/submissions/57b30dc9-829e-4f75-bf70-b217996ec36f

module
public import Definitions.hex_0a.hex_fb.Def_LeanNct_Defs
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_c1.hex_9f.Def_LeanNct_Auto_CalderonTransference
public import Definitions.hex_48.hex_21.Def_LeanNct_Auto_MultilinearInterpolation
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Data.Fin.Tuple.Sort
public import Definitions.hex_a2.hex_9a.Def_LeanNct_Auto_RealToErgodic

set_option autoImplicit true
@[expose] public section
public section
open Auto
universe u
open MeasureTheory Set
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {r0 D x : ℝ} (hr0 : 0 < r0)
    (hD : 0 ≤ D) (hx : 0 < x) :
    x * (2 ^ (1 - 1 / r0) * √D * x ^ (-1 / r0)) ^ (2 : ℕ) =
      2 * D * (2 * x) ^ (1 - 2 / r0) := by
  have htwo : (2 : ℝ) ^ ((1 - 1 / r0) * 2) =
      2 * 2 ^ (1 - 2 / r0) := by
    calc
      (2 : ℝ) ^ ((1 - 1 / r0) * 2) = 2 ^ (1 + (1 - 2 / r0)) := by
        congr 1
        ring
      _ = 2 ^ (1 : ℝ) * 2 ^ (1 - 2 / r0) :=
        Real.rpow_add (by norm_num) _ _
      _ = 2 * 2 ^ (1 - 2 / r0) := by norm_num
  have htwo_sq : ((2 : ℝ) ^ (1 - 1 / r0)) ^ (2 : ℕ) =
      (2 : ℝ) ^ ((1 - 1 / r0) * 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hxpow : x * (x ^ (-1 / r0)) ^ (2 : ℕ) = x ^ (1 - 2 / r0) := by
    calc
      x * (x ^ (-1 / r0)) ^ (2 : ℕ) =
          x ^ (1 : ℝ) * (x ^ (-1 / r0)) ^ (2 : ℝ) := by
        rw [Real.rpow_one]
        exact congrArg (fun z ↦ x * z)
          (Real.rpow_natCast (x ^ (-1 / r0)) 2).symm
      _ = x ^ (1 : ℝ) * x ^ ((-1 / r0) * 2) := by
        rw [← Real.rpow_mul hx.le]
      _ = x ^ (1 + (-1 / r0) * 2) := (Real.rpow_add hx _ _).symm
      _ = x ^ (1 - 2 / r0) := by
        congr 1
        field_simp
        ring
  rw [mul_pow, mul_pow, Real.sq_sqrt hD, htwo_sq]
  calc
    x * ((2 : ℝ) ^ ((1 - 1 / r0) * 2) * D * (x ^ (-1 / r0)) ^ (2 : ℕ)) =
        (2 : ℝ) ^ ((1 - 1 / r0) * 2) * D *
          (x * (x ^ (-1 / r0)) ^ (2 : ℕ)) := by ring
    _ = (2 : ℝ) ^ ((1 - 1 / r0) * 2) * D * x ^ (1 - 2 / r0) := by rw [hxpow]
    _ = 2 * D * (2 * x) ^ (1 - 2 / r0) := by
      rw [htwo, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hx.le]
      ring
end Auto
