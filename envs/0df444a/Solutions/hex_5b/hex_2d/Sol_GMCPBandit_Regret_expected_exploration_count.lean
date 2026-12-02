-- Prove2me | solution 1 for GMCPBandit.Regret.expected_exploration_count
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:10:05.370031+00:00
-- url     : https://prove2.me/submissions/4e260ad6-7a45-461b-86ad-8367231bd2e7

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

private lemma t1a_harmonic (T : ℕ) : ∑ s ∈ Finset.Icc 1 T, (1 / (s : ℝ)) ≤ 1 + Real.log T := by
  have h := harmonic_le_one_add_log T
  simp_rw [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
  simpa [one_div] using h

private lemma t1a_prob_explore {Ω : Type*} [MeasurableSpace Ω] {K : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P] (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K) (hVA : IsExplorationCoins P V A)
    (t : ℕ) (ht : 1 ≤ t) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    P.real {ω | V t ω ≤ c} = c := by
  rw [measureReal_def, show {ω | V t ω ≤ c} = V t ⁻¹' Set.Iic c from rfl,
    ← Measure.map_apply (hVA.measurable_V t ht) measurableSet_Iic, hVA.law_V t ht,
    Measure.restrict_apply measurableSet_Iic]
  have : Set.Iic c ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 c := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    constructor
    · rintro ⟨h1, h2, _⟩; exact ⟨h2, h1⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2, h1, h2.trans hc1⟩
  rw [this, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hc0]

end GMCPBandit.Regret

open GMCPBandit.Regret

theorem solution {Ω : Type*} [MeasurableSpace Ω] {K : ℕ} (P : Measure Ω)
    [IsProbabilityMeasure P] (V : ℕ → Ω → ℝ) (A : ℕ → Ω → Fin K)
    (hVA : IsExplorationCoins P V A) (t0 : ℝ) (ht0 : 0 ≤ t0) (T : ℕ) :
    ∑ t ∈ Finset.Icc 1 T, P.real {ω | explore t0 (fun s => V s ω) t} ≤ t0 * (1 + Real.log T) := by
  calc ∑ t ∈ Finset.Icc 1 T, P.real {ω | explore t0 (fun s => V s ω) t}
      = ∑ t ∈ Finset.Icc 1 T, min 1 (t0 / t) := by
        refine Finset.sum_congr rfl fun t ht => ?_
        have ht1 : 1 ≤ t := (Finset.mem_Icc.mp ht).1
        exact t1a_prob_explore P V A hVA t ht1 _ (le_min zero_le_one (by positivity))
          (min_le_left _ _)
    _ ≤ ∑ t ∈ Finset.Icc 1 T, t0 * (1 / (t : ℝ)) :=
        Finset.sum_le_sum fun t _ => (min_le_right _ _).trans (by rw [mul_one_div])
    _ = t0 * ∑ t ∈ Finset.Icc 1 T, (1 / (t : ℝ)) := by rw [Finset.mul_sum]
    _ ≤ t0 * (1 + Real.log T) := mul_le_mul_of_nonneg_left (t1a_harmonic T) ht0

