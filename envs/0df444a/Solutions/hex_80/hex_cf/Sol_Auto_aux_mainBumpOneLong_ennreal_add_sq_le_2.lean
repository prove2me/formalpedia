-- Prove2me | solution 2 for Auto.aux_mainBumpOneLong_ennreal_add_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:28:11.195667+00:00
-- url     : https://prove2.me/submissions/fef77a7a-639f-4c5b-8f87-a18c31df77d2

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (u v : ℝ≥0∞) :
    (u + v) ^ (2 : ℝ) ≤ 2 * (u ^ (2 : ℝ) + v ^ (2 : ℝ)) := by
  simp only [ENNReal.rpow_two]
  by_cases hu : u = ∞
  · simp [hu]
  by_cases hv : v = ∞
  · simp [hv]
  have hu2 : u ^ (2 : ℕ) ≠ ∞ := ENNReal.pow_ne_top hu
  have hv2 : v ^ (2 : ℕ) ≠ ∞ := ENNReal.pow_ne_top hv
  have hsum : u ^ (2 : ℕ) + v ^ (2 : ℕ) ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hu2, hv2⟩
  have hrhs : 2 * (u ^ (2 : ℕ) + v ^ (2 : ℕ)) ≠ ∞ :=
    ENNReal.mul_ne_top (by simp) hsum
  rw [← ENNReal.toReal_le_toReal (by simp [hu, hv]) hrhs,
    ENNReal.toReal_pow, ENNReal.toReal_add hu hv,
    ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_add hu2 hv2, ENNReal.toReal_pow,
    ENNReal.toReal_pow]
  nlinarith [sq_nonneg (u.toReal - v.toReal)]
end Auto
