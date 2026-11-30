-- Prove2me | solution 1 for Kyprianou.Ch05.rateOneRealPoissonCountExistsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T09:33:38.248182+00:00
-- url     : https://prove2.me/submissions/2e74a6e0-d795-422c-8be6-d218f29cedce

import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_aa.hex_46.Def_Kyprianou_Ch01_RiskQueueCore
import Theorems.hex_f9.hex_e2.Thm_levy_foundations_compoundPoissonDriverExists
import Theorems.hex_fe.hex_4c.Thm_AvramDividend_Classical_avram_a06_compoundPoissonStartsZeroAE_public
import Theorems.hex_5d.hex_29.Thm_levy_foundations_compoundPoissonJumpCountLaw
import Theorems.hex_46.hex_c7.Thm_AvramDividend_Classical_avram_a06_compound_jumpCount_measurable_public
import Theorems.hex_e9.hex_f5.Thm_Kyprianou_Ch01_sourceJumpCountMonotoneAndLtIffPublic
import Theorems.hex_ed.hex_6e.Thm_Kyprianou_Ch01_compoundPoissonDriverArrivalStrictMonoDivergesPublic
import Theorems.hex_35.hex_0b.Thm_Kyprianou_Ch02_bvLevyIsLevyProcessOfAEEqV1
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Theorems.hex_7c.hex_ae.Thm_Kyprianou_Ch05_compoundPoissonZeroPremiumLevyV1
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal BigOperators
set_option autoImplicit false

/-- Use a rate-one compound-Poisson driver with deterministic marks -1. The zero-premium surplus equals the natural jump count almost surely, and the count is monotone, measurable and has Poisson marginals. Its zero-time patch has a pointwise zero start and inherits the Lévy law. -/
theorem solution
 :
    ∃ (Λ : Type) (_ : MeasurableSpace Λ) (Q : Measure Λ)
      (_ : IsProbabilityMeasure Q) (N : ℝ≥0 → Λ → ℕ),
      IsLevyProcess (fun t w => (N t w : ℝ)) Q ∧
      (∀ t, Measurable (N t)) ∧
      (∀ᵐ w ∂Q, Monotone (fun t => N t w)) ∧
      (∀ t : ℝ≥0, 0 < t → 0 < Q {w | N t w = 1}) := by
  obtain ⟨Ω, m, Q, τ, M, hQ, hd⟩ :=
    levy_foundations_compoundPoissonDriverExists 1 one_pos (Measure.dirac (-1 : ℝ))
  letI : MeasurableSpace Ω := m
  letI : IsProbabilityMeasure Q := hQ
  have hD : IsCompoundPoissonDriver τ M 1 (Measure.dirac (-1 : ℝ)) Q :=
    ⟨hd.measurable_interarrival, hd.measurable_mark, hd.indep, hd.law_interarrival, hd.law_mark⟩
  let N : ℝ≥0 → Ω → ℕ := fun t w => if t = 0 then 0 else
    LevyFoundations.jumpCount (fun n => LevyFoundations.arrival τ n w) (t : ℝ)
  have h0 : ∀ᵐ w ∂Q, Kyprianou.Ch01.riskSurplus τ M 0 0 0 w = 0 := by
    filter_upwards [AvramDividend.Classical.avram_a06_compoundPoissonStartsZeroAE_public hd one_pos 0] with w hw
    change 0 + 0 * (0 : ℝ) - ProbabilityTheory.compoundPoisson 0 τ M 0 w = 0
    change ProbabilityTheory.compoundPoisson 0 τ M 0 w = 0 at hw
    simp [hw]
  have hZ := @Kyprianou.Ch05.compoundPoissonZeroPremiumLevyV1 Ω m Q hQ τ M 1 one_pos (Measure.dirac (-1 : ℝ))
    inferInstance hD h0
  have hmarks : ∀ᵐ w ∂Q, ∀ n, M n w = -1 := by
    rw [ae_all_iff]
    intro n
    exact (hd.law_mark n).ae_eq_of_dirac
  refine ⟨Ω, m, Q, hQ, N, ?_, ?_, ?_, ?_⟩
  · apply Kyprianou.Ch02.bvLevyIsLevyProcessOfAEEqV1 Q _ _ hZ
    · funext w
      simp [N]
    · filter_upwards [hmarks] with w hw t
      by_cases ht : t = 0
      · simp [N, ht]
      · simp only [N, ht, if_false, Kyprianou.Ch01.riskSurplus,
          Kyprianou.Ch01.aggregateClaims, compoundPoisson, piecewisePath, hw,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          zero_mul, add_zero, zero_add, zero_sub, mul_neg, mul_one, neg_neg]
        rfl
  · intro t
    by_cases ht : t = 0
    · simp [N, ht, measurable_const]
    · simpa only [N, ht, if_false] using
        AvramDividend.Classical.avram_a06_compound_jumpCount_measurable_public τ hd.measurable_interarrival (t : ℝ)
  · obtain ⟨hstrict, htop⟩ := Kyprianou.Ch01.compoundPoissonDriverArrivalStrictMonoDivergesPublic
      Q 1 one_pos τ M (Measure.dirac (-1 : ℝ)) hD
    filter_upwards [hstrict, htop] with w hs ht
    have hs' : StrictMono (fun n => LevyFoundations.arrival τ n w) := hs
    have ht' : Tendsto (fun n => LevyFoundations.arrival τ n w) atTop atTop := ht
    have hm : Monotone (LevyFoundations.jumpCount (fun n => LevyFoundations.arrival τ n w)) :=
      (Kyprianou.Ch01.sourceJumpCountMonotoneAndLtIffPublic _ hs ht).2
    intro s t hst
    by_cases hsz : s = 0
    · simp [N, hsz]
    have htz : t ≠ 0 := ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hsz) hst)
    simpa only [N, hsz, htz, if_false] using
      hm (show (s : ℝ) ≤ (t : ℝ) from hst)
  · intro t ht
    have htz := ne_of_gt ht
    have hNm : Measurable (N t) := by
      simpa only [N, htz, if_false] using
        AvramDividend.Classical.avram_a06_compound_jumpCount_measurable_public τ hd.measurable_interarrival (t : ℝ)
    have hLaw : Q.map (N t) = poissonMeasure t := by
      simpa only [N, htz, if_false, one_mul] using
        levy_foundations_compoundPoissonJumpCountLaw hd one_pos t
    change 0 < Q (N t ⁻¹' {1})
    rw [← Measure.map_apply hNm (measurableSet_singleton 1), hLaw, poissonMeasure_singleton]
    positivity

