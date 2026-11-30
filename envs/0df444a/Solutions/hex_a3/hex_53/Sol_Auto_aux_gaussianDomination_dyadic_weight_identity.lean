-- Prove2me | solution 1 for Auto.aux_gaussianDomination_dyadic_weight_identity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:19:17.143709+00:00
-- url     : https://prove2.me/submissions/a1b20f35-6965-499d-a6e9-438f38f036cc

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℝ) (m : ℕ) :
    Real.rpow 2 N * Real.rpow 2 ((1 - N) * (m : ℝ)) * ((2 : ℝ) ^ m)⁻¹ =
      Real.rpow 2 (-N * ((m : ℝ) - 1)) := by
  have hneg : ((2 : ℝ) ^ m)⁻¹ = Real.rpow 2 (-(m : ℝ)) := by
    simp only [← Real.rpow_natCast]
    exact (Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) (m : ℝ)).symm
  rw [hneg]
  have hfirst : Real.rpow 2 N * Real.rpow 2 ((1 - N) * (m : ℝ)) =
      Real.rpow 2 (N + (1 - N) * (m : ℝ)) :=
    (Real.rpow_add (x := (2 : ℝ)) (by norm_num) N ((1 - N) * (m : ℝ))).symm
  rw [hfirst]
  have hsecond : Real.rpow 2 (N + (1 - N) * (m : ℝ)) * Real.rpow 2 (-(m : ℝ)) =
      Real.rpow 2 (N + (1 - N) * (m : ℝ) + -(m : ℝ)) :=
    (Real.rpow_add (x := (2 : ℝ)) (by norm_num) _ _).symm
  rw [hsecond]
  congr 1
  ring
end Auto
