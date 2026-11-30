-- Prove2me | solution 1 for Auto.aux_secondGaussianQ_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:14:47.231019+00:00
-- url     : https://prove2.me/submissions/a7815557-c768-40f1-aa20-7b9ac746a892

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_dd.hex_f4.Thm_Auto_aux_secondGaussianQ_normalized_bound

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N l : ℕ) (c : ℝ) (phiHat : ℝ → ℂ)
    (mu lambda : ℝ) (hc : 0 ≤ c) (hmu : 0 < mu) (hmulambda : mu ≤ lambda)
    (hlambda : lambda ≤ 1 / 2) (hphi : ContDiff ℝ N phiHat)
    (hsupp : tsupport phiHat ⊆ Set.Icc (-1 : ℝ) 1)
    (hphiBound : ∀ m : ℕ, m ≤ N → ∀ xi : ℝ, ‖iteratedDeriv m phiHat xi‖ ≤ c)
    (hl : l ≤ N) (xi : ℝ) :
    ‖iteratedDeriv l (aux_secondGaussianQ phiHat mu lambda) xi‖ ≤
      2 * c * (2 * Real.pi) ^ l * C_gaussianBumpEstimate l := by
  have hnorm := aux_secondGaussianQ_normalized_bound N l c phiHat mu lambda hc hmu hmulambda
    hlambda hphi hsupp hphiBound hl xi
  have hbase : 0 < 2 * Real.pi := by positivity
  have hpow : ((2 * Real.pi)⁻¹ : ℝ) ^ l * (2 * Real.pi) ^ l = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hbase.ne', one_pow]
  calc
    ‖iteratedDeriv l (aux_secondGaussianQ phiHat mu lambda) xi‖ =
        (1 : ℝ) * ‖iteratedDeriv l (aux_secondGaussianQ phiHat mu lambda) xi‖ := by ring
    _ = (((2 * Real.pi)⁻¹ : ℝ) ^ l * (2 * Real.pi) ^ l) *
        ‖iteratedDeriv l (aux_secondGaussianQ phiHat mu lambda) xi‖ := by rw [hpow]
    _ = (((2 * Real.pi)⁻¹ : ℝ) ^ l *
          ‖iteratedDeriv l (aux_secondGaussianQ phiHat mu lambda) xi‖) * (2 * Real.pi) ^ l := by
      ring
    _ ≤ (2 * c * C_gaussianBumpEstimate l) * (2 * Real.pi) ^ l :=
      mul_le_mul_of_nonneg_right hnorm (pow_nonneg hbase.le _)
    _ = 2 * c * (2 * Real.pi) ^ l * C_gaussianBumpEstimate l := by ring
end Auto
