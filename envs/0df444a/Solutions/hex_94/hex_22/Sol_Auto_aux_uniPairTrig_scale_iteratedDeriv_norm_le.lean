-- Prove2me | solution 1 for Auto.aux_uniPairTrig.scale_iteratedDeriv_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:25:12.158269+00:00
-- url     : https://prove2.me/submissions/928125f0-2d8b-40c8-945d-68e952091862

module
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped FourierTransform Real Convolution Pointwise
noncomputable section
open Auto.aux_uniPairTrig
namespace Auto.aux_uniPairTrig
theorem _root_.solution {H : ℝ → ℝ} (q : ℕ) (C : ℝ)
    (hH : ∀ x, ‖iteratedDeriv q H x‖ ≤ C) (x : ℝ) :
    ‖-(Real.pi / 2) * iteratedDeriv q H x‖ ≤ (8 / 5 : ℝ) * C := by
  calc
    ‖-(Real.pi / 2) * iteratedDeriv q H x‖ = |Real.pi / 2| *
        ‖iteratedDeriv q H x‖ := by rw [norm_mul, Real.norm_eq_abs, abs_neg]
    _ ≤ (8 / 5 : ℝ) * C := by
      gcongr
      · rw [abs_of_nonneg (by positivity)]
        nlinarith [Real.pi_lt_d2]
      · exact hH x
end Auto.aux_uniPairTrig
