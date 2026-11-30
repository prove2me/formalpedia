-- Prove2me | solution 1 for Kyprianou.Ch06.finiteMeasureNonnegativeLaplaceRegular
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T18:02:38.324247+00:00
-- url     : https://prove2.me/submissions/28399ac6-20ea-42bb-b914-a2bd964c8740

import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Analysis.Calculus.DiffContOnCl
import Mathlib.MeasureTheory.Integral.Bochner.Basic
open MeasureTheory ProbabilityTheory Complex Filter Set Topology
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution  {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (Y : Ω → ℝ) (hm : AEMeasurable Y P) (hY : ∀ᵐ ω ∂P, 0 ≤ Y ω) :
    let F : ℂ → ℂ := fun z => ∫ ω, Complex.exp (-z * (Y ω : ℂ)) ∂P
    DiffContOnCl ℂ F {z : ℂ | 0 < z.re} := by
  dsimp only
  have hb (z : ℂ) (hz : 0 ≤ z.re) :
      ∀ᵐ ω ∂P, ‖Complex.exp (-z * (Y ω : ℂ))‖ ≤ 1 := by
    filter_upwards [hY] with ω hω
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    simp only [Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hz) hω
  constructor
  · intro z hz
    have hsub : Set.Iio (0 : ℝ) ⊆
        ProbabilityTheory.integrableExpSet Y P := by
      intro u hu
      change Integrable (fun ω => Real.exp (u * Y ω)) P
      refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
      filter_upwards [hY] with ω hω
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      apply Real.exp_le_one_iff.mpr
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_lt hu) hω
    have hneg : (-z).re ∈ interior
        (ProbabilityTheory.integrableExpSet Y P) := by
      apply interior_mono hsub
      rw [isOpen_Iio.interior_eq]
      simpa using (neg_lt_zero.mpr (show 0 < z.re from hz))
    have h := (ProbabilityTheory.hasDerivAt_complexMGF hneg).differentiableAt
    have he : (fun w : ℂ => ∫ ω, Complex.exp (-w * (Y ω : ℂ)) ∂P) =
        (fun w : ℂ => ProbabilityTheory.complexMGF Y P (-w)) := by
      funext w
      rfl
    rw [he]
    exact (h.comp z differentiableAt_id.neg).differentiableWithinAt
  · rw [Complex.closure_setOfPred_lt_re]
    intro z hz
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1 : ℝ))
    · exact Eventually.of_forall fun w => by fun_prop
    · filter_upwards [self_mem_nhdsWithin] with w hw
      exact hb w hw
    · exact integrable_const 1
    · exact Eventually.of_forall fun ω =>
        (show Continuous (fun w : ℂ => Complex.exp (-w * (Y ω : ℂ))) by fun_prop).continuousAt.continuousWithinAt
