-- Prove2me | solution 1 for Auto.aux_mean_profile_sSup_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:56:01.149371+00:00
-- url     : https://prove2.me/submissions/285addfd-7fc5-4287-8eff-34c10a0692f3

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
theorem _root_.solution (n : ℕ) (A : ℝ) (F : ℝ → ℂ)
    (h : ∀ xi : ℝ, ((2 * Real.pi)⁻¹ : ℝ) ^ n * ‖iteratedDeriv n F xi‖ ≤ A) :
    ((2 * Real.pi)⁻¹ : ℝ) ^ n *
      sSup (Set.range fun xi : ℝ => ‖iteratedDeriv n F xi‖) ≤ A := by
  have hq : 0 < ((2 * Real.pi)⁻¹ : ℝ) ^ n := by positivity
  have hs : sSup (Set.range fun xi : ℝ => ‖iteratedDeriv n F xi‖) ≤
      A / ((2 * Real.pi)⁻¹ : ℝ) ^ n := by
    apply csSup_le
    · exact Set.range_nonempty _
    rintro _ ⟨xi, rfl⟩
    apply (le_div_iff₀ hq).2
    calc
      ‖iteratedDeriv n F xi‖ * ((2 * Real.pi)⁻¹ : ℝ) ^ n =
          ((2 * Real.pi)⁻¹ : ℝ) ^ n * ‖iteratedDeriv n F xi‖ := by ring
      _ ≤ A := h xi
  calc
    ((2 * Real.pi)⁻¹ : ℝ) ^ n *
        sSup (Set.range fun xi : ℝ => ‖iteratedDeriv n F xi‖) ≤
      ((2 * Real.pi)⁻¹ : ℝ) ^ n * (A / ((2 * Real.pi)⁻¹ : ℝ) ^ n) :=
        mul_le_mul_of_nonneg_left hs hq.le
    _ = A := by field_simp [ne_of_gt hq]
end Auto
