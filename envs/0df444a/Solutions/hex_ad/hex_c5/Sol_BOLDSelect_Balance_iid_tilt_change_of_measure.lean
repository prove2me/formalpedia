-- Prove2me | solution 1 for BOLDSelect.Balance.iid_tilt_change_of_measure
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T15:55:33.700163+00:00
-- url     : https://prove2.me/submissions/53ebc901-1016-4b99-9d59-ef5ef4ce8d63

import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

/-- On the tilted law, the inverse density integrates back to the original law. -/
lemma cr1_back (F : Measure ℝ) [IsProbabilityMeasure F] (l : ℝ)
    (hl : Integrable (fun w => Real.exp (l * w)) F) (s : Set ℝ) (hs : MeasurableSet s) :
    ∫⁻ w in s, ENNReal.ofReal ((∫ w, Real.exp (l * w) ∂F) * Real.exp (-(l * w)))
      ∂(F.tilted (fun w => l * w)) = F s := by
  have hc : 0 < ∫ w, Real.exp (l * w) ∂F := integral_exp_pos hl
  rw [setLIntegral_tilted' _ _ hs]
  have : ∀ w : ℝ, ENNReal.ofReal (Real.exp (l * w) / ∫ w, Real.exp (l * w) ∂F) *
      ENNReal.ofReal ((∫ w, Real.exp (l * w) ∂F) * Real.exp (-(l * w))) = 1 := by
    intro w
    rw [← ENNReal.ofReal_mul (by positivity)]
    rw [show Real.exp (l * w) / (∫ w, Real.exp (l * w) ∂F) *
        ((∫ w, Real.exp (l * w) ∂F) * Real.exp (-(l * w))) =
        Real.exp (l * w) * Real.exp (-(l * w)) by field_simp]
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one]
  simp_rw [this]
  rw [setLIntegral_const, one_mul]

end BOLDSelect.Balance

open BOLDSelect.Balance

theorem solution (F : Measure ℝ) [IsProbabilityMeasure F] (l : ℝ)
    (hl : Integrable (fun w => Real.exp (l * w)) F) (m : ℕ) :
    Measure.pi (fun _ : Fin m => F) =
      (Measure.pi (fun _ : Fin m => F.tilted (fun w => l * w))).withDensity
        (fun y => ENNReal.ofReal ((∫ w, Real.exp (l * w) ∂F) ^ m *
          Real.exp (-(l * ∑ i, y i)))) := by
  have : IsProbabilityMeasure (F.tilted (fun w => l * w)) := isProbabilityMeasure_tilted hl
  set c := ∫ w, Real.exp (l * w) ∂F with hc
  have hc0 : 0 < c := integral_exp_pos hl
  set F' := F.tilted (fun w => l * w) with hF'
  set g : ℝ → ℝ≥0∞ := fun w => ENNReal.ofReal (c * Real.exp (-(l * w))) with hg
  refine Measure.pi_eq fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator
    (MeasurableSet.univ_pi hs)]
  have hpt : ∀ y : Fin m → ℝ, (Set.univ.pi s).indicator (fun y => ENNReal.ofReal (c ^ m *
      Real.exp (-(l * ∑ i, y i)))) y = ∏ i, (s i).indicator g (y i) := by
    intro y
    have hD : ENNReal.ofReal (c ^ m * Real.exp (-(l * ∑ i, y i))) = ∏ i, g (y i) := by
      simp only [hg]
      rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity), Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, Finset.mul_sum,
        Finset.sum_neg_distrib]
    by_cases hy : y ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hy, hD]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hy i (Set.mem_univ i))]
    · rw [Set.indicator_of_notMem hy]
      simp only [Set.mem_pi, Set.mem_univ, true_implies, not_forall] at hy
      obtain ⟨i, hi⟩ := hy
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi g)).symm
  simp_rw [hpt]
  have hmeas : ∀ i : Fin m, Measurable ((s i).indicator g) := fun i =>
    (by simp only [hg]; fun_prop : Measurable g).indicator (hs i)
  have hind : iIndepFun (fun (i : Fin m) (y : Fin m → ℝ) => (s i).indicator g (y i))
      (Measure.pi (fun _ : Fin m => F')) :=
    iIndepFun_pi (X := fun i => (s i).indicator g) (fun i => (hmeas i).aemeasurable)
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun Finset.univ _ hind
    (fun i => (hmeas i).comp (measurable_pi_apply i))]
  refine Finset.prod_congr rfl fun i _ => ?_
  have hev : ∫⁻ y, (s i).indicator g (y i) ∂(Measure.pi fun _ : Fin m => F') =
      ∫⁻ w, (s i).indicator g w ∂F' :=
    (measurePreserving_eval (fun _ : Fin m => F') i).lintegral_comp (hmeas i)
  rw [hev, lintegral_indicator (hs i)]
  exact cr1_back F l hl (s i) (hs i)


