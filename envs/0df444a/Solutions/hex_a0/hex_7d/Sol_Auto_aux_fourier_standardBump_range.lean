-- Prove2me | solution 1 for Auto.aux_fourier_standardBump_range
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T18:09:23.736069+00:00
-- url     : https://prove2.me/submissions/df3f98d0-05a0-492e-b3b8-9002f81e272e

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_c1.hex_0d.Thm_Auto_aux_standardBumpFiniteDensity_nonneg
public import Theorems.hex_a4.hex_c6.Thm_Auto_aux_standardBumpFiniteDensity_le_one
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
theorem _root_.solution (xi : ℝ) :
    ∃ r : ℝ, r ∈ Set.Icc (0 : ℝ) 1 ∧
      𝓕 (fun x : ℝ => (standardBump x : ℂ)) xi = r := by
  let h : ℂ := 𝓕 (fun x : ℝ => (standardBump x : ℂ)) xi
  have hdens := aux_standardBumpFiniteDensity_tendsto_fourier_standardBump xi
  change Tendsto (fun n : ℕ => (aux_standardBumpFiniteDensity (n + 1) xi : ℂ))
    atTop (nhds h) at hdens
  have hre : Tendsto (fun n : ℕ => aux_standardBumpFiniteDensity (n + 1) xi)
      atTop (nhds h.re) := by
    have h' := (Complex.continuous_re.tendsto h).comp hdens
    simpa only [Function.comp_def, Complex.ofReal_re] using h'
  have hupper : h.re ≤ 1 := le_of_tendsto' hre
    (fun n => aux_standardBumpFiniteDensity_le_one (n + 1) xi)
  have hneg : Tendsto (fun n : ℕ => -aux_standardBumpFiniteDensity (n + 1) xi)
      atTop (nhds (-h.re)) := hre.neg
  have hlower : 0 ≤ h.re := by
    have hle : -h.re ≤ 0 := le_of_tendsto' hneg
      (fun n => neg_nonpos.mpr (aux_standardBumpFiniteDensity_nonneg (n + 1) xi))
    linarith
  have him : Tendsto (fun n : ℕ => (aux_standardBumpFiniteDensity (n + 1) xi : ℂ).im)
      atTop (nhds h.im) := by
    exact (Complex.continuous_im.tendsto h).comp hdens
  have himzero : h.im = 0 := by
    have him' : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (nhds h.im) := by
      simpa using him
    exact tendsto_nhds_unique him' tendsto_const_nhds
  refine ⟨h.re, ⟨hlower, hupper⟩, ?_⟩
  change h = (h.re : ℂ)
  apply Complex.ext <;> simp [himzero]
end Auto
