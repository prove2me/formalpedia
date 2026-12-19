-- Prove2me | solution 1 for PrimeGap186.trial_fragment_renewal_identity
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T12:09:35.328629+00:00
-- url     : https://prove2.me/submissions/4e909ced-4fc5-4179-8606-0dfda0ce7d3c
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
import Theorems.hex_91.hex_b0.Thm_PrimeGap186_size_bias_to_renewal
import Theorems.hex_1b.hex_36.Thm_PrimeGap186_trial_fragment_truncated_first_moment
open MeasureTheory
open scoped ENNReal
noncomputable section
namespace PrimeGap186
namespace CapGrid

private theorem finiteProductLaw (μ : ℤ → Measure (FiniteMeasure ℝ)) :
    IsFiniteMeasure (Measure.infinitePi μ) := by
  by_cases h : ∀ i, IsProbabilityMeasure (μ i)
  · let : ∀ i, IsProbabilityMeasure (μ i) := h
    infer_instance
  · rw [Measure.infinitePi, dif_neg h]
    infer_instance

theorem finiteLaw : IsFiniteMeasure trialPhysicalMeasure := by
  let := finiteProductLaw (fun k : ℤ => finitePoissonLaw (cappedDyadicIntensity (trialLargestCap : ℝ) k))
  unfold trialPhysicalMeasure fragmentLaw
  constructor
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

attribute [local instance] finiteLaw

end CapGrid
end PrimeGap186
end
open PrimeGap186 MeasureTheory
theorem solution :
    let F := fun (k : ℕ) (u : ℝ) =>
      (trialPhysicalMeasure {x : FiniteMeasure ℝ | (x.mass : ℝ) / (trialMesh : ℝ) < u ∧
        (x : Measure ℝ) (Set.Ioi ((k:ℝ)*(trialMesh:ℝ))) = 0}).toReal / (trialMesh:ℝ)
    ∀ k ∈ ({68225,49152,46580} : Finset ℕ), ∀ x : ℝ, 0 < x →
      x * F k x = ∫ y in (0:ℝ)..x, 2 * F k y - F k (y-k) := by
  intro F k hk x hx
  letI := CapGrid.finiteLaw
  let T := fun a : FiniteMeasure ℝ => (a.mass : ℝ) / (trialMesh : ℝ)
  let A := {a : FiniteMeasure ℝ | (a : Measure ℝ) (Set.Ioi ((k:ℝ)*(trialMesh:ℝ))) = 0}
  let ν := trialPhysicalMeasure.restrict A
  have hm : Measurable T := by
    have e : T = fun a : FiniteMeasure ℝ =>
        ((a : Measure ℝ) Set.univ).toReal / (trialMesh:ℝ) := by
      funext a
      rw [← FiniteMeasure.ennreal_mass]
      rfl
    rw [e]
    exact ((Measure.measurable_coe MeasurableSet.univ).comp
      measurable_subtype_coe).ennreal_toReal.div_const _
  have hn : ∀ a, 0 ≤ T a := fun a => div_nonneg (by positivity)
    (by norm_num [trialMesh])
  have he (y : ℝ) : F k y = ν.real {a | T a < y} / (trialMesh:ℝ) := by
    unfold ν
    rw [measureReal_restrict_apply (measurableSet_lt hm measurable_const)]
    rfl
  have h := size_bias_to_renewal ν T hm hn k x (Nat.cast_nonneg _) hx
    (trial_fragment_truncated_first_moment k hk x hx)
  let G := fun y => ν.real {a | T a < y}
  change x * G x = ∫ y in (0:ℝ)..x, 2 * G y - G (y-k) at h
  have e (y : ℝ) : 2 * F k y - F k (y-k) = (2 * G y - G (y-k)) / (trialMesh:ℝ) := by
    rw [he, he, sub_div, mul_div_assoc]
  simp_rw [e]
  rw [intervalIntegral.integral_div, he, ← mul_div_assoc]
  exact congrArg (fun z => z / (trialMesh:ℝ)) h
