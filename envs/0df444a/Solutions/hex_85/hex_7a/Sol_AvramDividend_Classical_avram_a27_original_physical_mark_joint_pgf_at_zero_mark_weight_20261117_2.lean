-- Prove2me | solution 2 for AvramDividend.Classical.avram_a27_original_physical_mark_joint_pgf_at_zero_mark_weight_20261117
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-17T23:26:10.957253+00:00
-- url     : https://prove2.me/submissions/cfcfc917-70a3-466e-874e-fd76ec45f018

import Theorems.hex_00.hex_9f.Thm_AvramDividend_Classical_avram_a27_original_physical_count_HasLaw_pgf_exact_20261117
import Mathlib.Probability.HasLaw
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal BigOperators
noncomputable section
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (hFinite : X.ν (Iio (0 : ℝ)) ≠ ⊤)
    (t : ℝ≥0) (J : Ω → ℝ)
    (hJEq : J =ᵐ[P] fun ω =>
      ∑' u : ℝ≥0, if 0 < u ∧ u ≤ t then
        X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u
      else 0)
    (K : Ω → ℕ) (r : ℝ≥0)
    (hK : Measurable K) (hLaw : HasLaw K (poissonMeasure r) P)
    (hCount : ∀ᵐ ω ∂P, (K ω : ℝ) =
      (((Measure.count.restrict {u : ℝ≥0 |
        0 < u ∧ X.X u ω -
          Function.leftLim (fun v : ℝ≥0 => X.X v ω) u ≠ 0}).map
        (fun u : ℝ≥0 => (u,
          X.X u ω - Function.leftLim (fun v : ℝ≥0 => X.X v ω) u)))
        (Ioc 0 t ×ˢ Iio (0 : ℝ))).toReal)
    (z : ℝ) :
    (∫ ω, z ^ (K ω) * Real.exp ((0 : ℝ) * J ω) ∂P) =
      Real.exp ((r : ℝ) * (z - 1)) := by
  have hcount :=
    avram_a27_original_physical_count_HasLaw_pgf_exact_20261117
      P K r hLaw z
  simpa only [zero_mul, Real.exp_zero, mul_one] using hcount
