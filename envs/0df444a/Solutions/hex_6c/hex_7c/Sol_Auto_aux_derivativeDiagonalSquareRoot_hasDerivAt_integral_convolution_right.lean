-- Prove2me | solution 1 for Auto.aux_derivativeDiagonalSquareRoot_hasDerivAt_integral_convolution_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:22:57.993543+00:00
-- url     : https://prove2.me/submissions/5105e31d-0bb4-414f-8af3-6e6f48d444b7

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
theorem _root_.solution
    (f g : ℝ → ℝ) (x A B : ℝ) (hf : Integrable f)
    (hg : Continuous g)
    (hgBound : ∀ z : ℝ, |g z| ≤ A)
    (hgDeriv : ∀ z : ℝ, HasDerivAt g (deriv g z) z)
    (hgDerivBound : ∀ z : ℝ, |deriv g z| ≤ B) :
    Integrable (fun y : ℝ => f y * deriv g (x - y)) ∧
      HasDerivAt (fun z : ℝ => ∫ y : ℝ, f y * g (z - y))
        (∫ y : ℝ, f y * deriv g (x - y)) x := by
  let F : ℝ → ℝ → ℝ := fun z y => f y * g (z - y)
  let F' : ℝ → ℝ → ℝ := fun z y => f y * deriv g (z - y)
  have hFmeas (z : ℝ) : AEStronglyMeasurable (F z) volume := by
    apply hf.aestronglyMeasurable.mul
    exact (hg.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  have hFint : Integrable (F x) := by
    refine (hf.norm.const_mul A).mono' (hFmeas x) ?_
    filter_upwards [] with y
    dsimp [F]
    change |f y * g (x - y)| ≤ A * |f y|
    rw [abs_mul]
    calc
      |f y| * |g (x - y)| ≤ |f y| * A :=
        mul_le_mul_of_nonneg_left (hgBound _) (abs_nonneg _)
      _ = A * ‖f y‖ := by rw [Real.norm_eq_abs]; ring
  have hF'derivMeas : AEStronglyMeasurable (F' x) volume := by
    apply hf.aestronglyMeasurable.mul
    exact ((stronglyMeasurable_deriv g).comp_measurable
      (measurable_const.sub measurable_id)).aestronglyMeasurable
  have hboundInt : Integrable (fun y : ℝ => B * ‖f y‖) := hf.norm.const_mul B
  have hbound : ∀ᵐ y : ℝ ∂volume, ∀ z ∈ Set.univ,
      ‖F' z y‖ ≤ B * ‖f y‖ := by
    filter_upwards [] with y z hz
    dsimp [F']
    rw [abs_mul]
    calc
      |f y| * |deriv g (z - y)| ≤ |f y| * B :=
        mul_le_mul_of_nonneg_left (hgDerivBound _) (abs_nonneg _)
      _ = B * |f y| := by ring
  have hdiff : ∀ᵐ y : ℝ ∂volume, ∀ z ∈ Set.univ,
      HasDerivAt (F · y) (F' z y) z := by
    filter_upwards [] with y z hz
    dsimp [F, F']
    simpa using
      ((hgDeriv (z - y)).comp z ((hasDerivAt_id z).sub (hasDerivAt_const z y))).const_mul (f y)
  obtain ⟨hderivInt, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := F) (F' := F') (bound := fun y : ℝ => B * ‖f y‖)
    (s := Set.univ) (x₀ := x) univ_mem
    (Filter.Eventually.of_forall hFmeas) hFint hF'derivMeas hbound hboundInt hdiff
  simpa only [F, F'] using ⟨hderivInt, hderiv⟩
end Auto
