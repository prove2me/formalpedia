-- Prove2me | solution 1 for AvramDividend.Classical.negative_levy_real_tail_tonelli_of_integrable
-- status  : ACCEPTED   (disprove)
-- author  : @DerDachDecker
-- created : 2026-12-01T01:53:17.937019+00:00
-- url     : https://prove2.me/submissions/c00868ca-2ffa-441f-9b0b-7c27ea9f1d88

import Mathlib
open MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section

theorem solution : ¬ (∀
    (ν : Measure ℝ) (hSupp : ν (Ici (0 : ℝ)) = 0)
    (hTailFin : ∀ t : ℝ, 0 < t → ν (Iio (-t)) < ⊤)
    (θ : ℝ) (hθ : 0 < θ)
    (hFn : Integrable (fun y : ℝ => ∫ t in (0 : ℝ)..(-y), 1 - Real.exp (-θ * t)) ν),
    IntegrableOn (fun t : ℝ => (1 - Real.exp (-θ * t)) * (ν (Iio (-t))).toReal) (Ioi (0 : ℝ)) ∧
    (∫ y : ℝ, ∫ t in (0 : ℝ)..(-y),
      1 - Real.exp (-θ * t) ∂ν) =
    (∫ t in Ioi (0 : ℝ),
      (1 - Real.exp (-θ * t)) * (ν (Iio (-t))).toReal)) := by
  intro H
  set ν : Measure ℝ := Measure.dirac (-1 : ℝ) with hν
  have hSupp : ν (Ici (0 : ℝ)) = 0 := by
    rw [hν, Measure.dirac_apply' _ measurableSet_Ici]; simp
  have hTail : ∀ t : ℝ, 0 < t → ν (Iio (-t)) < ⊤ := fun t _ => measure_lt_top _ _
  have hFn : Integrable (fun y : ℝ => ∫ t in (0 : ℝ)..(-y), 1 - Real.exp (-1 * t)) ν := by
    rw [hν]
    exact (integrable_const _).congr (ae_eq_dirac _).symm
  obtain ⟨-, hEq⟩ := H ν hSupp hTail 1 one_pos hFn
  -- the left side vanishes: the integrand is a positive constant on (1, ∞)
  set I : ℝ → ℝ := fun y => ∫ t in (0 : ℝ)..(-y), 1 - Real.exp (-1 * t) ∂ν with hI
  have hIc : ∀ y, 1 < y → I y = Real.exp 1 - 1 := by
    intro y hy
    simp only [hI]
    rw [intervalIntegral.integral_of_ge (by linarith), hν, restrict_dirac' measurableSet_Ioc,
      if_pos (show (-1 : ℝ) ∈ Ioc (-y) 0 by constructor <;> linarith), integral_dirac]
    ring_nf
  have hnot : ¬ Integrable I volume := by
    intro hint
    have h1 : IntegrableOn I (Ioi 1) volume := hint.integrableOn
    have h2 : IntegrableOn (fun _ : ℝ => Real.exp 1 - 1) (Ioi 1) volume :=
      h1.congr_fun (fun y hy => hIc y hy) measurableSet_Ioi
    rw [integrableOn_const_iff] at h2
    rcases h2 with h2 | h2
    · have h3 := Real.add_one_lt_exp (x := 1) one_ne_zero
      rw [enorm_eq_zero] at h2
      linarith
    · simp at h2
  have hL : ∫ y : ℝ, I y = 0 := integral_undef hnot
  -- the right side is positive
  have hR : 0 < ∫ t in Ioi (0 : ℝ), (1 - Real.exp (-1 * t)) * (ν (Iio (-t))).toReal := by
    have hfun : ∀ t ∈ Ioi (0 : ℝ), (1 - Real.exp (-1 * t)) * (ν (Iio (-t))).toReal =
        (Iio (1 : ℝ)).indicator (fun t => 1 - Real.exp (-1 * t)) t := by
      intro t _
      rw [hν, Measure.dirac_apply' _ measurableSet_Iio]
      by_cases ht : t < 1
      · rw [Set.indicator_of_mem (show (-1 : ℝ) ∈ Iio (-t) by simp; linarith),
          Set.indicator_of_mem (show t ∈ Iio (1 : ℝ) from ht)]
        simp
      · rw [Set.indicator_of_notMem (show (-1 : ℝ) ∉ Iio (-t) by simp; linarith),
          Set.indicator_of_notMem (show t ∉ Iio (1 : ℝ) from ht)]
        simp
    rw [setIntegral_congr_fun measurableSet_Ioi hfun, integral_indicator measurableSet_Iio,
      Measure.restrict_restrict measurableSet_Iio, Iio_inter_Ioi, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one]
    apply intervalIntegral.intervalIntegral_pos_of_pos_on
    · exact (by fun_prop : Continuous fun t : ℝ => 1 - Real.exp (-1 * t)).intervalIntegrable _ _
    · intro t ht
      have : -1 * t < 0 := by linarith [ht.1]
      linarith [Real.exp_lt_one_iff.mpr this]
    · exact zero_lt_one
  rw [← hEq] at hR
  have : (∫ y : ℝ, I y) = ∫ y : ℝ, ∫ t in (0 : ℝ)..(-y), 1 - Real.exp (-1 * t) ∂ν := rfl
  rw [← this, hL] at hR
  exact lt_irrefl _ hR
