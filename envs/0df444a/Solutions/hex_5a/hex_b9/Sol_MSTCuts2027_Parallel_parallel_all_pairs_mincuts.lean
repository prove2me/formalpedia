-- Prove2me | solution 1 for MSTCuts2027.Parallel.parallel_all_pairs_mincuts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:55:44.341648+00:00
-- url     : https://prove2.me/submissions/293ee7b2-0287-4856-a4a2-04aaa997b432

import Definitions.hex_16.hex_62.Def_FlowsNetworks_MultiTerminal_SpanningSubtree
import Definitions.hex_12.hex_b5.Def_MSTCuts2027_Parallel_CutModel
import Definitions.hex_de.hex_c3.Def_MSTCuts2027_Parallel_Machine
import Definitions.hex_c6.hex_0f.Def_MSTCuts2027_Parallel_Algorithms
import Theorems.hex_84.hex_d0.Thm_MSTCuts2027_Parallel_analysis_algorithm_4

open MSTCuts2027.Parallel

theorem solution :
    ∃ (A : Program) (entry cD cW k : ℕ), ∀ (n : ℕ) (F : Finset (Fin n) → ℝ),
      IsSymmetricCutFunction F →
      ∀ P : Oracle ℝ n, IsMincutOracle F P →
      ∀ DP WP : ℕ, (∀ u v : Fin n, u ≠ v → (P u v).depth ≤ DP ∧ (P u v).work ≤ WP) →
        ∃ o : Outcome ℝ,
          Halts (⟨(n + 2) ^ k, P⟩ : Machine ℝ n) A entry [] (initialStore ℝ n) o ∧
          AllPairsOutput F o.store ∧
          (2 ≤ n →
            o.depth ≤ cD * (Nat.clog 2 n * DP + (Nat.clog 2 n) ^ 2) ∧
            o.work ≤ cW * (n * Nat.clog 2 n * WP + n ^ 2)) := by
  obtain ⟨cD, cW, h⟩ := analysis_algorithm_4
  exact ⟨algorithms, Prog.pMain, cD, cW, 6, fun n F hF P hP DP WP hb => h n F hF P hP DP WP hb⟩
