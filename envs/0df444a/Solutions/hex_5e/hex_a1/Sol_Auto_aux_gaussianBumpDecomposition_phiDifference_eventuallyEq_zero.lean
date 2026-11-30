-- Prove2me | solution 1 for Auto.aux_gaussianBumpDecomposition_phiDifference_eventuallyEq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:37:23.442139+00:00
-- url     : https://prove2.me/submissions/c990d732-1651-48ac-91bf-e3124d8c7ae8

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
theorem _root_.solution (phiHat : ℝ → ℂ)
    (hplateau : ∀ xi ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), phiHat xi = 1)
    (a b : ℝ) :
    (fun xi : ℝ => phiHat (a * xi) - phiHat (b * xi)) =ᶠ[nhds 0] 0 := by
  have hI : Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) ∈ nhds (0 : ℝ) := by
    apply Ioo_mem_nhds <;> norm_num
  have ha : ContinuousAt (fun xi : ℝ => a * xi) 0 := by fun_prop
  have hb : ContinuousAt (fun xi : ℝ => b * xi) 0 := by fun_prop
  have hIa : Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) ∈ nhds (a * 0) := by simpa using hI
  have hIb : Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) ∈ nhds (b * 0) := by simpa using hI
  have ha' := ha.preimage_mem_nhds hIa
  have hb' := hb.preimage_mem_nhds hIb
  filter_upwards [ha', hb'] with xi hxa hxb
  change a * xi ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) at hxa
  change b * xi ∈ Set.Ioo (-(1 / 2 : ℝ)) (1 / 2) at hxb
  rw [hplateau _ ⟨hxa.1.le, hxa.2.le⟩, hplateau _ ⟨hxb.1.le, hxb.2.le⟩]
  norm_num
end Auto
