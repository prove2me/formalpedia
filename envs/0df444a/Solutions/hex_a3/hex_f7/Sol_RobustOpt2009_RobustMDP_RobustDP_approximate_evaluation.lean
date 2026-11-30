-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.approximate_evaluation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T17:39:10.755636+00:00
-- url     : https://prove2.me/submissions/6a7c0bcc-6cfe-4c01-b0ea-ff1bd32b54e5

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust
import Theorems.hex_66.hex_b4.Thm_RobustOpt2009_RobustMDP_RobustDP_bellman_monotone_nonexpansive

open RobustOpt2009.RobustMDP

lemma RDPAE.pv_lt {n m N : ℕ} (M : Robust.Model n m N) (u : Robust.Control n m N) (t : ℕ) (h : t < N) :
    Robust.policyValue M u t = fun i => Robust.actionValue M ⟨t, h⟩ i (u ⟨t, h⟩ i) (Robust.policyValue M u (t + 1)) := by
  rw [Robust.policyValue, dif_pos h]

lemma RDPAE.pv_ge {n m N : ℕ} (M : Robust.Model n m N) (u : Robust.Control n m N) (t : ℕ) (h : ¬ t < N) :
    Robust.policyValue M u t = M.terminal := by
  rw [Robust.policyValue, dif_neg h]

open RDPAE in
theorem solution {n m N : ℕ} (M : Robust.Model n m N) (u : Robust.Control n m N)
    (w : ℕ → Fin n → ℝ) (ε : ℝ) (hT : ∀ t, N ≤ t → w t = M.terminal)
    (hrec : ∀ (t : ℕ) (h : t < N) (i : Fin n),
      |w t i - Robust.actionValue M ⟨t, h⟩ i (u ⟨t, h⟩ i) (w (t + 1))| ≤ ε) :
    ∀ (t : ℕ) (i : Fin n), |w t i - Robust.policyValue M u t i| ≤ ((N - t : ℕ) : ℝ) * ε := by
  rcases isEmpty_or_nonempty (Fin m) with hm | hm
  · -- no actions: if N > 0 there are no controls at stage 0 when n > 0; handle generally
    have key : ∀ k t, N ≤ t + k → ∀ i : Fin n,
        |w t i - Robust.policyValue M u t i| ≤ ((N - t : ℕ) : ℝ) * ε := by
      intro k
      induction k with
      | zero =>
        intro t ht i
        rw [hT t (by omega), pv_ge M u t (by omega), show N - t = 0 by omega]; simp
      | succ k ih =>
        intro t ht i
        by_cases h : t < N
        · exact (hm.false (u ⟨t, h⟩ i)).elim
        · rw [hT t (by omega), pv_ge M u t h, show N - t = 0 by omega]; simp
    exact fun t i => key N t (by omega) i
  have key : ∀ k t, N ≤ t + k → ∀ i : Fin n,
      |w t i - Robust.policyValue M u t i| ≤ ((N - t : ℕ) : ℝ) * ε := by
    intro k
    induction k with
    | zero =>
      intro t ht i
      rw [hT t (by omega), pv_ge M u t (by omega), show N - t = 0 by omega]; simp
    | succ k ih =>
      intro t ht i
      by_cases h : t < N
      · have hN : ((N - t : ℕ) : ℝ) = ((N - (t + 1) : ℕ) : ℝ) + 1 := by
          rw [show N - t = N - (t + 1) + 1 by omega]; push_cast; ring
        have hne := (RobustDP.bellman_monotone_nonexpansive M ⟨t, h⟩ (w (t + 1))
          (Robust.policyValue M u (t + 1))).2.2 (((N - (t + 1) : ℕ) : ℝ) * ε)
          (fun j => ih (t + 1) (by omega) j) i (u ⟨t, h⟩ i)
        have h1 := hrec t h i
        rw [pv_lt M u t h]
        show |w t i - Robust.actionValue M ⟨t, h⟩ i (u ⟨t, h⟩ i) (Robust.policyValue M u (t + 1))| ≤ _
        rw [hN]
        calc _ ≤ |w t i - Robust.actionValue M ⟨t, h⟩ i (u ⟨t, h⟩ i) (w (t + 1))| +
              |Robust.actionValue M ⟨t, h⟩ i (u ⟨t, h⟩ i) (w (t + 1)) -
                Robust.actionValue M ⟨t, h⟩ i (u ⟨t, h⟩ i) (Robust.policyValue M u (t + 1))| :=
              abs_sub_le _ _ _
          _ ≤ ε + ((N - (t + 1) : ℕ) : ℝ) * ε := add_le_add h1 hne
          _ = (((N - (t + 1) : ℕ) : ℝ) + 1) * ε := by ring
      · rw [hT t (by omega), pv_ge M u t h, show N - t = 0 by omega]; simp
  exact fun t i => key N t (by omega) i
