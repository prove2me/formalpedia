-- Prove2me | solution 1 for ExactDynamicSSSP.ExpectedUpdate.theorem_6_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:05:57.234291+00:00
-- url     : https://prove2.me/submissions/c0a3c086-2f5d-4f58-80a4-47a9704e240d

import Mathlib
import Theorems.hex_79.hex_94.Thm_ExactDynamicSSSP_ExpectedUpdate_theorem_6_2
import Theorems.hex_a0.hex_c2.Thm_ExactDynamicSSSP_ExpectedUpdate_theorem_6_3
import Theorems.hex_b1.hex_ea.Thm_ExactDynamicSSSP_ExpectedUpdate_theorem_6_4
import Theorems.hex_47.hex_bd.Thm_ExactDynamicSSSP_ExpectedUpdate_theorem_6_5
import Theorems.hex_c1.hex_2a.Thm_ExactDynamicSSSP_ExpectedUpdate_updateWork_measurable
import Theorems.hex_b4.hex_08.Thm_ExactDynamicSSSP_ExpectedUpdate_query_correctness
import Theorems.hex_46.hex_3d.Thm_ExactDynamicSSSP_ExpectedUpdate_init_cost

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

open ExactDynamicSSSP.ExpectedUpdate in
theorem solution :
    (∀ C : ℝ, 0 < C → ∀ a : ℝ, 0 ≤ a → ∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 3 ≤ n →
      ∀ (s : Fin n) (m₀ : ℕ) (ops : ℕ → UpdKind) (t : ℕ), ValidOps n m₀ ops (t + 1) →
        (edgeCount m₀ ops t : ℝ) ≤ n + a * (n : ℝ) ^ ((2 : ℝ) / 3) →
          expectedWork n C s m₀ ops t ≤ ENNReal.ofReal K) ∧
    (∀ C : ℝ, 0 < C → ∀ γ : ℝ, 1 < γ → ∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 3 ≤ n →
      ∀ (s : Fin n) (m₀ : ℕ) (ops : ℕ → UpdKind) (t : ℕ), ValidOps n m₀ ops (t + 1) →
        n ≤ edgeCount m₀ ops t → (edgeCount m₀ ops t : ℝ) ≤ γ * n →
          expectedWork n C s m₀ ops t ≤
            ENNReal.ofReal (K * (Real.log n ^ 2 +
              ((edgeCount m₀ ops t : ℝ) - n) ^ 3 / (n : ℝ) ^ 2 * Real.log n))) ∧
    (∀ C : ℝ, 0 < C → ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → 3 ≤ n →
      ∀ (s : Fin n) (m₀ : ℕ) (ops : ℕ → UpdKind) (t : ℕ), ValidOps n m₀ ops (t + 1) →
        (1 + ε) * n ≤ (edgeCount m₀ ops t : ℝ) →
          expectedWork n C s m₀ ops t ≤ ENNReal.ofReal (K * Real.log n ^ 2)) ∧
    (∀ (n : ℕ) (s : Fin n) (ops : ℕ → UpdKind) (t : ℕ),
      Measurable (fun ω : Omega n (t + 1) => updateWork s ops (t + 1) ω t)) ∧
    (∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (G : WDigraph n) (s : Fin n) (ds : DS n),
      IsReachableState G s ds →
        IsSPT G s ds.par ∧ ∀ v : Fin n,
          (distQuery ds v).1 = G.dist s v ∧ ((distQuery ds v).2 : ℝ) ≤ K ∧
          (∀ l, (pathReport ds v).1 = some l →
            G.IsWalkFrom s v l ∧ l.Nodup ∧ G.walkWeight l = G.dist s v ∧
              ((pathReport ds v).2 : ℝ) ≤ K * l.length) ∧
          ((pathReport ds v).1 = none → G.dist s v = ⊤ ∧ ((pathReport ds v).2 : ℝ) ≤ K)) ∧
    (∃ K : ℝ, 0 < K ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (G : WDigraph n) (s : Fin n),
      ((initDS G s).cost : ℝ) ≤ K * (G.numArcs + n * Real.log n)) := by
  refine ⟨fun C hC a ha => theorem_6_3 C hC a ha, fun C hC γ hγ => theorem_6_2 C hC γ hγ,
    ?_, fun n s ops t => updateWork_measurable n s ops (t + 1) t, query_correctness, init_cost⟩
  intro C hC ε hε
  obtain ⟨K1, hK1, n1, h1⟩ := theorem_6_4 C hC ε 1024 hε (by norm_num)
  obtain ⟨K2, hK2, n2, h2⟩ := theorem_6_5 C hC
  refine ⟨max K1 K2, lt_max_of_lt_left hK1, max n1 n2, ?_⟩
  intro n hn hn3 s m₀ ops t hv hm
  have hl : 0 ≤ Real.log n ^ 2 := sq_nonneg _
  by_cases hc : (edgeCount m₀ ops t : ℝ) ≤ 1024 * n * Real.log n
  · refine (h1 n (le_trans (le_max_left _ _) hn) hn3 s m₀ ops t hv hm hc).trans ?_
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hl)
  · have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have h512 : 512 * (n : ℝ) * Real.log n ≤ edgeCount m₀ ops t := by
      push Not at hc
      nlinarith [hc, hlog, (Nat.cast_nonneg n : (0 : ℝ) ≤ n), mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) hlog]
    refine ((h2 n (le_trans (le_max_right _ _) hn) hn3 s).2 m₀ ops t hv h512).trans ?_
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) hl)
