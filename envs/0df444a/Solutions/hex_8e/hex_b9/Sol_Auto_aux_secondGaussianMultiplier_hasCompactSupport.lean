-- Prove2me | solution 1 for Auto.aux_secondGaussianMultiplier_hasCompactSupport
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:15:47.012861+00:00
-- url     : https://prove2.me/submissions/08849a63-3a96-44c5-9176-7ada662dee1a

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
theorem _root_.solution (phiHat : ℝ → ℂ) (mu lambda t nu : ℝ)
    (hlambda : lambda ≠ 0) (hsupp : tsupport phiHat ⊆ Set.Icc (-1 : ℝ) 1) :
    HasCompactSupport (secondGaussianMultiplier phiHat mu lambda t nu) := by
  have hphiCompact : HasCompactSupport phiHat :=
    isCompact_Icc.of_isClosed_subset isClosed_closure hsupp
  have hscaled : HasCompactSupport (fun xi : ℝ => phiHat (lambda * xi)) := by
    simpa only [smul_eq_mul] using hphiCompact.comp_smul hlambda
  have hdiff : HasCompactSupport (fun xi : ℝ => phiHat (lambda * xi) - phiHat xi) :=
    hscaled.sub hphiCompact
  have hQ : HasCompactSupport (aux_secondGaussianQ phiHat mu lambda) := by
    change HasCompactSupport
      ((fun xi : ℝ => (((Auto.gaussian (mu * xi))⁻¹ : ℝ) : ℂ)) *
        (fun xi : ℝ => phiHat (lambda * xi) - phiHat xi))
    exact hdiff.mul_left
  change HasCompactSupport (aux_secondGaussianQ phiHat mu lambda * aux_secondGaussianS t nu)
  exact hQ.mul_right
end Auto
