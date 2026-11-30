-- Prove2me | solution 1 for Auto.standardBumpProperties_fourierDerivativeEstimate
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:02:47.876889+00:00
-- url     : https://prove2.me/submissions/97e304c2-7941-4cb3-ada9-5c553db6613a

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_8c.hex_40.Thm_Auto_aux_standardBumpMultiplier_iteratedDeriv_le_low
public import Theorems.hex_a1.hex_93.Thm_Auto_aux_standardBumpMultiplier_iteratedDeriv_le_high

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (m N : ℕ) :
    eLpNorm (iteratedDeriv N
      (fun ξ : ℝ => (2 * Real.pi * Complex.I * (ξ : ℂ)) ^ m *
        FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)) ξ)) ⊤ volume ≤
      ENNReal.ofReal (C_standardBumpPropertiesTilde m N) := by
  have hpoint : ∀ ξ : ℝ,
      ‖iteratedDeriv N
        (fun u : ℝ => (2 * Real.pi * Complex.I * (u : ℂ)) ^ m *
          FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)) u) ξ‖ ≤
        C_standardBumpPropertiesTilde m N := by
    intro ξ
    by_cases hN : N ≤ 2
    · exact aux_standardBumpMultiplier_iteratedDeriv_le_low m N hN ξ
    · exact aux_standardBumpMultiplier_iteratedDeriv_le_high m N (by omega) ξ
  rw [eLpNorm_exponent_top]
  exact eLpNormEssSup_le_of_ae_bound (Eventually.of_forall hpoint)
end Auto
