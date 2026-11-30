-- Prove2me | solution 1 for Auto.aux_standardBump_contDiff_intervalConvolution_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:16:28.000909+00:00
-- url     : https://prove2.me/submissions/9a0ffbef-b319-4a11-b5ed-d2d239d0bb00

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_aa.hex_51.Thm_Auto_aux_intervalDensity_convolution_hasDerivAt

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution
    (n : ℕ) (f : ℝ → ℝ) (r : ℝ) (hr : 0 < r) (hf : ContDiff ℝ n f) :
    ContDiff ℝ (n + 1) (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
      aux_standardBumpIntervalDensity r) := by
  rw [contDiff_succ_iff_deriv]
  refine ⟨?_, ?_, ?_⟩
  · intro x
    exact (aux_intervalDensity_convolution_hasDerivAt f hf.continuous r x hr).differentiableAt
  · simp
  · have hderiv : deriv (f ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
        aux_standardBumpIntervalDensity r) = fun x : ℝ =>
        (f (x + r) - f (x - r)) / (2 * r) := by
      funext x
      exact (aux_intervalDensity_convolution_hasDerivAt f hf.continuous r x hr).deriv
    rw [hderiv]
    fun_prop
end Auto
