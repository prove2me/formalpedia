-- Prove2me | solution 1 for Auto.aux_phiJ_q_complex_sq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:26:06.507831+00:00
-- url     : https://prove2.me/submissions/f5a4ecbb-703c-4776-8783-c2be656a9ba8

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (theta p q : ℝ → ℝ)
    (hq : ∀ x, q x = √(2 * theta x ^ 2 - p x))
    (hrad : ∀ x, 0 ≤ 2 * theta x ^ 2 - p x) (x : ℝ) :
    (q x : ℂ) ^ 2 = 2 * (theta x : ℂ) ^ 2 - (p x : ℂ) := by
  rw [hq]
  norm_cast
  exact Real.sq_sqrt (hrad x)
end Auto
