-- Prove2me | solution 1 for MindUploadClock.affine_drift_feasible_iff
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T20:58:58.474381+00:00
-- url     : https://prove2.me/submissions/6dfb4b4c-4a1d-4b9f-a092-94c39b8bc75b

import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

theorem solution
    (n : ℕ) (t d : Fin (n+1) → ℝ) (s L U ε : ℝ)
    (hLU : L ≤ U) (_hε : 0 ≤ ε) :
    (∃ c : ℝ, L ≤ c ∧ c ≤ U ∧ ∀ i, |d i - (s * t i + c)| ≤ ε) ↔
      (∀ i, L - ε ≤ d i - s * t i ∧ d i - s * t i ≤ U + ε) ∧
      (∀ i j, d i - d j - s * (t i - t j) ≤ 2 * ε) := by
  constructor
  · rintro ⟨c, hL, hU, h⟩
    refine ⟨fun i => ?_, fun i j => ?_⟩
    · have := abs_le.mp (h i)
      constructor <;> linarith [this.1, this.2]
    · have hi := abs_le.mp (h i)
      have hj := abs_le.mp (h j)
      linarith [hi.1, hi.2, hj.1, hj.2]
  · rintro ⟨h1, h2⟩
    set M := Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (n+1) => d i - s * t i - ε)
    obtain ⟨k, -, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i : Fin (n+1) => d i - s * t i - ε)
    have hle : ∀ i, d i - s * t i - ε ≤ M := fun i =>
      Finset.le_sup' (fun i : Fin (n+1) => d i - s * t i - ε) (Finset.mem_univ i)
    have hk' : M = d k - s * t k - ε := hk
    refine ⟨max L M, le_max_left _ _, max_le hLU ?_, fun i => ?_⟩
    · rw [hk']; linarith [(h1 k).2]
    · rw [abs_le]
      constructor
      · rcases max_cases L M with ⟨h, -⟩ | ⟨h, -⟩
        · rw [h]; linarith [(h1 i).1]
        · rw [h, hk']; linarith [h2 k i]
      · have := le_max_right L M
        linarith [hle i]
