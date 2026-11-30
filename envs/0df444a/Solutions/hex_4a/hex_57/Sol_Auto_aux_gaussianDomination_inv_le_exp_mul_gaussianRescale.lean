-- Prove2me | solution 1 for Auto.aux_gaussianDomination_inv_le_exp_mul_gaussianRescale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:56:22.501952+00:00
-- url     : https://prove2.me/submissions/7f776507-b41a-400e-991f-0004d2634ef4

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_c0.hex_f8.Thm_Auto_aux_gaussianDomination_exp_mul_gaussian_ge_one

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution {t x : ℝ} (ht : 0 < t)
    (habs : |t⁻¹ * x| ≤ 1) :
    t⁻¹ ≤ Real.exp Real.pi * gaussianRescale t x := by
  have hbase := aux_gaussianDomination_exp_mul_gaussian_ge_one habs
  have hinv : 0 ≤ t⁻¹ := inv_nonneg.mpr ht.le
  unfold gaussianRescale
  calc
    t⁻¹ = t⁻¹ * 1 := by ring
    _ ≤ t⁻¹ * (Real.exp Real.pi * Auto.gaussian (t⁻¹ * x)) :=
      mul_le_mul_of_nonneg_left hbase hinv
    _ = Real.exp Real.pi * (t⁻¹ * Auto.gaussian (t⁻¹ * x)) := by ring
end Auto
