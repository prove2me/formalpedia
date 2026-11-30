-- Prove2me | solution 1 for BatchMaxService.Metric.approximate_tree_competitive
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:12:55.079639+00:00
-- url     : https://prove2.me/submissions/7e107d62-b2e5-42cc-9352-39d1c54a8f4c

import Theorems.hex_21.hex_38.Thm_BatchMaxService_Metric_phaseRun_trace
import Theorems.hex_ad.hex_03.Thm_BatchMaxService_Metric_phaseTrace_families
import Theorems.hex_9a.hex_cc.Thm_BatchMaxService_Metric_two_family_bound
import Theorems.hex_70.hex_72.Thm_BatchMaxService_Metric_phaseRun_deterministic
import Theorems.hex_d4.hex_0f.Thm_BatchMaxService_Metric_phaseRun_polyWork

open BatchMaxService.Metric

theorem solution (ρ : ℝ) (hρ : 1 ≤ ρ) :
    (∀ n (m : MetricSpace (Fin n)) (f : TreeProcedure n),
      letI : MetricSpace (Fin n) := m
      TreeApproximation ρ f →
      DeterministicOnline (phaseRun ρ f) ∧
      (∀ I : RequestInput n,
        let r := phaseRun ρ f I
        r.finished = true ∧ Feasible I r.state.log ∧
        ENNReal.ofReal (cost I r.state.log) ≤ ENNReal.ofReal (4 * (2 * ρ + 1)) * OPT I)) ∧
    ((∃ r : ℚ, (r : ℝ) = ρ) →
      ∀ f : ∀ n, MetricSpace (Fin n) → TreeProcedure n,
        (∀ n (m : MetricSpace (Fin n)),
          letI : MetricSpace (Fin n) := m
          TreeApproximation ρ (f n m)) →
        PolynomialTreeWork f → PolynomialPhaseWork ρ f) := by
  have hρ0 : (0 : ℝ) < ρ := by linarith
  refine ⟨?_, ?_⟩
  · intro n m f hf
    letI : MetricSpace (Fin n) := m
    refine ⟨phaseRun_deterministic ρ hρ0 f, ?_⟩
    intro I
    obtain ⟨hfin, -, -, hfeas, phs, htr, hcost⟩ := phaseRun_trace ρ hρ0 f hf I
    refine ⟨hfin, hfeas, ?_⟩
    obtain ⟨fam, hfam, hsum⟩ := phaseTrace_families I phs htr
    have hα : (0 : ℝ) ≤ 2 * ρ + 1 := by linarith
    have key := two_family_bound I fam hfam (ENNReal.ofReal (cost I (phaseRun ρ f I).state.log))
      (2 * ρ + 1) hα (by
        rw [← ENNReal.ofReal_mul hα, hsum]
        exact ENNReal.ofReal_le_ofReal hcost)
    simpa [mul_comm, mul_left_comm, mul_assoc] using key
  · intro _ f _ hw
    exact phaseRun_polyWork ρ f hw
