-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.approximate_recursion
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:15:35.984269+00:00
-- url     : https://prove2.me/submissions/d254b4b0-938d-4c41-8662-c622b3b557e3

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust
import Theorems.hex_66.hex_b4.Thm_RobustOpt2009_RobustMDP_RobustDP_bellman_monotone_nonexpansive

open RobustOpt2009.RobustMDP

lemma RDPAR.rv_lt {n m N : ℕ} (M : Robust.Model n m N) (t : ℕ) (h : t < N) :
    Robust.robustValue M t = fun i => ⨅ a : Fin m, Robust.actionValue M ⟨t, h⟩ i a (Robust.robustValue M (t + 1)) := by
  rw [Robust.robustValue, dif_pos h]

lemma RDPAR.rv_ge {n m N : ℕ} (M : Robust.Model n m N) (t : ℕ) (h : ¬ t < N) :
    Robust.robustValue M t = M.terminal := by
  rw [Robust.robustValue, dif_neg h]

open RDPAR in
theorem solution {n m N : ℕ} [Nonempty (Fin m)] (M : Robust.Model n m N)
    (w : ℕ → Fin n → ℝ) (ε : ℝ) (hT : ∀ t, N ≤ t → w t = M.terminal)
    (hrec : ∀ (t : ℕ) (h : t < N) (i : Fin n),
      |w t i - ⨅ a : Fin m, Robust.actionValue M ⟨t, h⟩ i a (w (t + 1))| ≤ ε) :
    ∀ (t : ℕ) (i : Fin n), |w t i - Robust.robustValue M t i| ≤ ((N - t : ℕ) : ℝ) * ε := by
  have key : ∀ k t, N ≤ t + k → ∀ i : Fin n,
      |w t i - Robust.robustValue M t i| ≤ ((N - t : ℕ) : ℝ) * ε := by
    intro k
    induction k with
    | zero =>
      intro t ht i
      rw [hT t (by omega), rv_ge M t (by omega), show N - t = 0 by omega]; simp
    | succ k ih =>
      intro t ht i
      by_cases h : t < N
      · have hN : ((N - t : ℕ) : ℝ) = ((N - (t + 1) : ℕ) : ℝ) + 1 := by
          rw [show N - t = N - (t + 1) + 1 by omega]; push_cast; ring
        have hne := (RobustDP.bellman_monotone_nonexpansive M ⟨t, h⟩ (w (t + 1))
          (Robust.robustValue M (t + 1))).2.1 (((N - (t + 1) : ℕ) : ℝ) * ε)
          (fun j => ih (t + 1) (by omega) j) i
        have h1 := hrec t h i
        rw [rv_lt M t h]
        show |w t i - ⨅ a : Fin m, Robust.actionValue M ⟨t, h⟩ i a (Robust.robustValue M (t + 1))| ≤ _
        rw [hN]
        calc _ ≤ |w t i - ⨅ a : Fin m, Robust.actionValue M ⟨t, h⟩ i a (w (t + 1))| +
              |(⨅ a : Fin m, Robust.actionValue M ⟨t, h⟩ i a (w (t + 1))) -
                ⨅ a : Fin m, Robust.actionValue M ⟨t, h⟩ i a (Robust.robustValue M (t + 1))| :=
              abs_sub_le _ _ _
          _ ≤ ε + ((N - (t + 1) : ℕ) : ℝ) * ε := add_le_add h1 hne
          _ = (((N - (t + 1) : ℕ) : ℝ) + 1) * ε := by ring
      · rw [hT t (by omega), rv_ge M t h, show N - t = 0 by omega]; simp
  exact fun t i => key N t (by omega) i
