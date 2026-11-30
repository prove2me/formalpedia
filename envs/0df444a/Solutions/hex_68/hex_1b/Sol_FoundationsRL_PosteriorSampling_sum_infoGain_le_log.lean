-- Prove2me | solution 1 for FoundationsRL.PosteriorSampling.sum_infoGain_le_log
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T06:08:49.214985+00:00
-- url     : https://prove2.me/submissions/e46c4f97-3820-404b-a0c6-b922a4443c02

import Theorems.hex_24.hex_d2.Thm_FoundationsRL_PosteriorSampling_expectedInfoGain_eq_entropy_drop

open MeasureTheory ProbabilityTheory BanditAlgorithm InformationTheory FoundationsRL.PosteriorSampling
open scoped ENNReal

namespace PSM7

lemma shannonEnt_nonneg {A : ℕ} (P : Measure (Fin A)) [IsProbabilityMeasure P] :
    0 ≤ shannonEnt P := by
  unfold shannonEnt
  refine Finset.sum_nonneg fun a _ => Real.negMulLog_nonneg ENNReal.toReal_nonneg ?_
  have : P {a} ≤ 1 := prob_le_one
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using this)

lemma shannonEnt_le_log {A : ℕ} [NeZero A] (P : Measure (Fin A)) [IsProbabilityMeasure P] :
    shannonEnt P ≤ Real.log A := by
  unfold shannonEnt
  have hA : (0 : ℝ) < A := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne A)
  have hsum : ∑ a : Fin A, (P {a}).toReal = 1 := by
    rw [← ENNReal.toReal_sum (fun a _ => measure_ne_top P _)]
    rw [sum_measure_singleton]; simp
  have hJ := Real.concaveOn_negMulLog.le_map_sum (t := Finset.univ) (w := fun _ : Fin A => (A : ℝ)⁻¹)
    (p := fun a => (P {a}).toReal) (fun _ _ => by positivity)
    (by simp [Finset.card_univ, Fintype.card_fin])
    (fun _ _ => Set.mem_Ici.2 ENNReal.toReal_nonneg)
  simp only [smul_eq_mul] at hJ
  rw [← Finset.mul_sum, ← Finset.mul_sum, hsum, mul_one] at hJ
  have h2 : Real.negMulLog (A : ℝ)⁻¹ = (A : ℝ)⁻¹ * Real.log A := by
    simp [Real.negMulLog, Real.log_inv]
  rw [h2] at hJ
  exact le_of_mul_le_mul_left hJ (by positivity)

end PSM7

open PSM7 in
theorem solution {A : ℕ} [NeZero A]
    (μ : Measure (BanditModel A)) [IsProbabilityMeasure μ] (sel : OptimalSelection A)
    (π : BanditPolicy A) (T : ℕ) :
    (∑ t ∈ Finset.range T, expectedInfoGain μ sel π t) ≠ ⊤ ∧
      (∑ t ∈ Finset.range T, expectedInfoGain μ sel π t).toReal =
        condEnt μ sel π 0 - condEnt μ sel π T ∧
      condEnt μ sel π 0 - condEnt μ sel π T ≤ Real.log A := by
  have hfin : ∀ t, expectedInfoGain μ sel π t ≠ ⊤ := fun t =>
    (expectedInfoGain_eq_entropy_drop μ sel π t).1
  refine ⟨ENNReal.sum_ne_top.2 fun t _ => hfin t, ?_, ?_⟩
  · rw [ENNReal.toReal_sum fun t _ => hfin t]
    simp_rw [fun t => (expectedInfoGain_eq_entropy_drop μ sel π t).2]
    exact Finset.sum_range_sub' (fun t => condEnt μ sel π t) T
  · have hprob : ∀ n (h : BanditHistory A n), IsProbabilityMeasure (optPosterior μ sel π n h) :=
      fun n h => by
        unfold optPosterior
        exact Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
    have h0 : condEnt μ sel π 0 ≤ Real.log A := by
      unfold condEnt
      have hA : (0 : ℝ) ≤ Real.log A := Real.log_natCast_nonneg A
      by_cases hi : Integrable (fun h => shannonEnt (optPosterior μ sel π 0 h)) (histLaw μ π 0)
      · calc ∫ h, shannonEnt (optPosterior μ sel π 0 h) ∂histLaw μ π 0
            ≤ ∫ _h, Real.log A ∂histLaw μ π 0 :=
              integral_mono hi (integrable_const _) fun h => by
                haveI := hprob 0 h; exact shannonEnt_le_log _
          _ = Real.log A := by simp
      · rw [integral_undef hi]; exact hA
    have hT : 0 ≤ condEnt μ sel π T := by
      unfold condEnt
      exact integral_nonneg fun h => by haveI := hprob T h; exact shannonEnt_nonneg _
    linarith
