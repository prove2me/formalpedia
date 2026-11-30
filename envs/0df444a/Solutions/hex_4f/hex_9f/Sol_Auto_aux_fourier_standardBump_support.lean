-- Prove2me | solution 1 for Auto.aux_fourier_standardBump_support
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:08:36.478211+00:00
-- url     : https://prove2.me/submissions/26696126-8382-4776-9bb5-fb3b051db1de

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_61.hex_85.Thm_Auto_aux_standardBumpFiniteDensity_support_stated
public import Theorems.hex_b2.hex_38.Thm_Auto_aux_standardBumpFiniteDensity_tendsto_fourier_standardBump

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution :
    Function.support (𝓕 (fun x : ℝ => (standardBump x : ℂ))) ⊆ Set.Icc (-1 : ℝ) 1 := by
  intro xi hxi
  by_contra hxiIcc
  have hdens := aux_standardBumpFiniteDensity_tendsto_fourier_standardBump xi
  have hzero (n : ℕ) : aux_standardBumpFiniteDensity (n + 1) xi = 0 := by
    apply Function.notMem_support.mp
    intro hmem
    apply hxiIcc
    have htail : 0 ≤ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := by positivity
    have hmem' := aux_standardBumpFiniteDensity_support_stated (n + 1) hmem
    exact ⟨by linarith [hmem'.1], by linarith [hmem'.2]⟩
  have hzeroTend : Tendsto (fun n : ℕ => (aux_standardBumpFiniteDensity (n + 1) xi : ℂ))
      atTop (nhds 0) := by
    convert tendsto_const_nhds using 1
    funext n
    simp [hzero n]
  exact hxi (tendsto_nhds_unique hdens hzeroTend)
end Auto
