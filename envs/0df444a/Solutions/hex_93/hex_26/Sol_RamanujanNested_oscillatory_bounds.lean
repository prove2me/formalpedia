-- Prove2me | solution 1 for RamanujanNested.oscillatory_bounds
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T06:54:17.973434+00:00
-- url     : https://prove2.me/submissions/caf5497f-582b-42ee-8a62-c10c6e4df544

module
public import Definitions.hex_8c.hex_dc.Def_RamanujanNested_ControlledNegative
public import Definitions.hex_a7.hex_ad.Def_RamanujanNested_Convergence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Definitions.hex_14.hex_cc.Def_RamanujanNested_Oscillatory

set_option autoImplicit true
@[expose] public section
open RamanujanNested
namespace RamanujanNested
theorem _root_.solution {α : ℝ} (hα : 0 ≤ α) (k : ℕ) :
    1 - α ≤ oscillatoryCoeff α k ∧ oscillatoryCoeff α k ≤ 1 + α := by
  unfold oscillatoryCoeff
  have hlo := Real.neg_one_le_sin (k : ℝ)
  have hhi := Real.sin_le_one (k : ℝ)
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hlo hα]
  · nlinarith [mul_le_mul_of_nonneg_left hhi hα]
end RamanujanNested
