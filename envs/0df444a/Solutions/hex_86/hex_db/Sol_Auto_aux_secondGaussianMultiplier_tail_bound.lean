-- Prove2me | solution 1 for Auto.aux_secondGaussianMultiplier_tail_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:28:50.472815+00:00
-- url     : https://prove2.me/submissions/cb17f295-ea9a-4baa-812b-895dbbc71742

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_d4.hex_28.Thm_Auto_aux_secondGaussianMultiplier_iteratedDeriv_eq_zero_of_abs_lt
public import Theorems.hex_44.hex_f5.Thm_Auto_aux_secondGaussianMultiplier_pointwise_bound

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) (c : ℝ) (phiHat : ℝ → ℂ)
    (mu lambda t nu : ℝ) (hc : 0 ≤ c) (hmu : 0 < mu) (hmulambda : mu ≤ lambda)
    (hlambda : lambda ≤ 1 / 2) (ht : Real.sqrt 3 / 2 ≤ t)
    (hnu : nu ∈ Set.Ico (-1 : ℝ) 0)
    (hplateau : ∀ u ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2), phiHat u = 1)
    (hphi : ContDiff ℝ N phiHat)
    (hsupp : tsupport phiHat ⊆ Set.Icc (-1 : ℝ) 1)
    (hphiBound : ∀ m : ℕ, m ≤ N → ∀ xi : ℝ, ‖iteratedDeriv m phiHat xi‖ ≤ c)
    (xi : ℝ) :
    ‖iteratedDeriv N (secondGaussianMultiplier phiHat mu lambda t nu) xi‖ ≤
      (2 * c * ∑ l ∈ Finset.range (N + 1), (N.choose l : ℝ) * (2 * Real.pi) ^ l *
        C_gaussianBumpEstimate l * C_faaDiBruno (N - l)) *
        (if (1 / 2 : ℝ) ≤ |xi| then |xi| ^ (-2 : ℝ) else 0) := by
  have hlambda0 : 0 ≤ lambda := hmu.le.trans hmulambda
  by_cases hxi : (1 / 2 : ℝ) ≤ |xi|
  · rw [if_pos hxi]
    rw [Real.rpow_neg (abs_nonneg xi) (2 : ℝ)]
    have hpow : |xi| ^ (2 : ℝ) = |xi| ^ (2 : ℕ) := by
      norm_num [Real.rpow_natCast]
    rw [hpow]
    simpa only [inv_pow] using
      aux_secondGaussianMultiplier_pointwise_bound N c phiHat mu lambda t nu hc hmu hmulambda
        hlambda ht hnu hphi hsupp hphiBound xi hxi
  · rw [if_neg hxi]
    have hxi' : |xi| < 1 / 2 := lt_of_not_ge hxi
    rw [aux_secondGaussianMultiplier_iteratedDeriv_eq_zero_of_abs_lt N phiHat mu lambda t nu
      hlambda0 hlambda hplateau hxi']
    norm_num
end Auto
