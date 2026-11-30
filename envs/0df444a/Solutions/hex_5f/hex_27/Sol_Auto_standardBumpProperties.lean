-- Prove2me | solution 1 for Auto.standardBumpProperties
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:09:27.67101+00:00
-- url     : https://prove2.me/submissions/82ed17fd-ab97-4337-bcaf-024a68b9b72d

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_d3.hex_f6.Thm_Auto_standardBumpProperties_l1Convergence
public import Theorems.hex_39.hex_58.Thm_Auto_standardBumpProperties_linfConvergence
public import Theorems.hex_17.hex_4a.Thm_Auto_standardBumpProperties_fourierShape
public import Theorems.hex_78.hex_6d.Thm_Auto_standardBumpProperties_schwartz
public import Theorems.hex_93.hex_65.Thm_Auto_standardBumpProperties_fourierDerivativeEstimate
public import Theorems.hex_83.hex_7c.Thm_Auto_standardBumpProperties_derivativeDecay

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
    Tendsto (fun n : ℕ => eLpNorm (standardBumpFinite n - standardBump) 1 volume)
      atTop (nhds 0) ∧
    Tendsto (fun n : ℕ => eLpNorm (standardBumpFinite n - standardBump) ⊤ volume)
      atTop (nhds 0) ∧
    (∃ Phi : SchwartzMap ℝ ℂ, ∀ x : ℝ, Phi x = (standardBump x : ℂ)) ∧
    (∀ ξ : ℝ, ∃ r : ℝ, r ∈ Set.Icc (0 : ℝ) 1 ∧
      FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)) ξ = r) ∧
    Function.support (FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ))) ⊆
      Set.Icc (-1 : ℝ) 1 ∧
    (∀ ξ ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
      FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)) ξ = 1) ∧
    (∀ m N : ℕ, eLpNorm (iteratedDeriv N
      (fun ξ : ℝ => (2 * Real.pi * Complex.I * (ξ : ℂ)) ^ m *
        FourierTransform.fourier (fun x : ℝ => (standardBump x : ℂ)) ξ)) ⊤ volume ≤
      ENNReal.ofReal (C_standardBumpPropertiesTilde m N)) ∧
    ∀ m N : ℕ, ∀ x : ℝ,
      ‖iteratedDeriv m (fun y : ℝ => (standardBump y : ℂ)) x‖ ≤
        C_standardBumpProperties m N * bracketBump x ^ N := by
  obtain ⟨hfourierRange, hfourierSupport, hfourierPlateau⟩ :=
    standardBumpProperties_fourierShape
  exact ⟨standardBumpProperties_l1Convergence,
    standardBumpProperties_linfConvergence,
    standardBumpProperties_schwartz,
    hfourierRange,
    hfourierSupport,
    hfourierPlateau,
    standardBumpProperties_fourierDerivativeEstimate,
    standardBumpProperties_derivativeDecay⟩
end Auto
