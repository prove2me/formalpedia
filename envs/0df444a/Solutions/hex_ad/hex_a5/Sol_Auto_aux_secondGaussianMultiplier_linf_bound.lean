-- Prove2me | solution 1 for Auto.aux_secondGaussianMultiplier_linf_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:34:59.468475+00:00
-- url     : https://prove2.me/submissions/66eb0da8-933a-4e55-99c8-269734365f89

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_bd.hex_58.Thm_Auto_aux_C_gaussianBumpEstimate_nonneg
public import Theorems.hex_4d.hex_17.Thm_Auto_aux_C_faaDiBruno_nonneg
public import Theorems.hex_05.hex_fd.Thm_Auto_aux_secondGaussian_linf_tail_bound
public import Theorems.hex_86.hex_db.Thm_Auto_aux_secondGaussianMultiplier_tail_bound
public import Theorems.hex_86.hex_d7.Thm_Auto_aux_secondGaussian_constant_normalization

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
    (hphiBound : ∀ m : ℕ, m ≤ N → ∀ xi : ℝ, ‖iteratedDeriv m phiHat xi‖ ≤ c) :
    ((2 * Real.pi)⁻¹ : ℝ) ^ N *
      sSup (Set.range fun xi : ℝ =>
        ‖iteratedDeriv N (secondGaussianMultiplier phiHat mu lambda t nu) xi‖) ≤
      c * C_secondGaussianEstimate N := by
  let A : ℝ := 2 * c * ∑ l ∈ Finset.range (N + 1), (N.choose l : ℝ) *
    (2 * Real.pi) ^ l * C_gaussianBumpEstimate l * C_faaDiBruno (N - l)
  have hA : 0 ≤ A := by
    dsimp [A]
    apply mul_nonneg
    · exact mul_nonneg (by norm_num) hc
    · apply Finset.sum_nonneg
      intro l _
      apply mul_nonneg
      · apply mul_nonneg
        · apply mul_nonneg <;> positivity
        · exact aux_C_gaussianBumpEstimate_nonneg l
      · exact aux_C_faaDiBruno_nonneg _
  have hraw : sSup (Set.range fun xi : ℝ =>
      ‖iteratedDeriv N (secondGaussianMultiplier phiHat mu lambda t nu) xi‖) ≤ 4 * A := by
    exact aux_secondGaussian_linf_tail_bound A hA (by
      intro xi
      simpa only [A] using aux_secondGaussianMultiplier_tail_bound N c phiHat mu lambda t nu
        hc hmu hmulambda hlambda ht hnu hplateau hphi hsupp hphiBound xi)
  have hraw' : sSup (Set.range fun xi : ℝ =>
      ‖iteratedDeriv N (secondGaussianMultiplier phiHat mu lambda t nu) xi‖) ≤
      8 * c * ∑ l ∈ Finset.range (N + 1), (N.choose l : ℝ) * (2 * Real.pi) ^ l *
        C_gaussianBumpEstimate l * C_faaDiBruno (N - l) := by
    calc
      sSup (Set.range fun xi : ℝ =>
          ‖iteratedDeriv N (secondGaussianMultiplier phiHat mu lambda t nu) xi‖) ≤ 4 * A := hraw
      _ = 8 * c * ∑ l ∈ Finset.range (N + 1), (N.choose l : ℝ) * (2 * Real.pi) ^ l *
          C_gaussianBumpEstimate l * C_faaDiBruno (N - l) := by
        dsimp [A]
        ring
  calc
    ((2 * Real.pi)⁻¹ : ℝ) ^ N *
        sSup (Set.range fun xi : ℝ =>
          ‖iteratedDeriv N (secondGaussianMultiplier phiHat mu lambda t nu) xi‖) ≤
      ((2 * Real.pi)⁻¹ : ℝ) ^ N *
        (8 * c * ∑ l ∈ Finset.range (N + 1), (N.choose l : ℝ) * (2 * Real.pi) ^ l *
          C_gaussianBumpEstimate l * C_faaDiBruno (N - l)) :=
      mul_le_mul_of_nonneg_left hraw' (by positivity)
    _ = c * C_secondGaussianEstimate N := aux_secondGaussian_constant_normalization N c
end Auto
