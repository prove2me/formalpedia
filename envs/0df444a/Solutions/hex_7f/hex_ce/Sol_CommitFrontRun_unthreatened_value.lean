-- Prove2me | solution 1 for CommitFrontRun.unthreatened_value
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T00:22:06.77715+00:00
-- url     : https://prove2.me/submissions/b9503697-4388-4329-b348-bf7bc5da1bff

import Mathlib
import Definitions.hex_ee.hex_d3.Def_CommitFrontRun_Model_stateValueA
import Definitions.hex_2c.hex_da.Def_CommitFrontRun_Model_IsEquilibrium

open CommitFrontRun

theorem solution {S Msg : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype Msg] [DecidableEq Msg] [Nonempty Msg] (M : Model S Msg)
    (B : StratB Msg) (s : S) (hthreat : B.threat (M.σA s) = 0) :
    IsGreatest {v | ∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ y ∈ Set.Icc (0 : ℝ) 1, v = M.stateValueA B s x y}
        (max (-M.c + M.β * (M.PA s - M.c)) 0) ∧
      ∀ A : StratA S, M.IsEquilibrium A B → 0 < M.p s →
        M.stateValueA B s (A.commit s) (A.reveal s) =
          max (-M.c + M.β * (M.PA s - M.c)) 0 := by
  have hval : ∀ x y, M.stateValueA B s x y = x * (-M.c + M.β * (y * (M.PA s - M.c))) := by
    intro x y
    simp only [Model.stateValueA, hthreat, mul_zero, sub_zero, one_mul]
    ring
  have hc := M.c_pos
  have hβ := M.β_nonneg
  -- upper bound on the box
  have hub : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      M.stateValueA B s x y ≤ max (-M.c + M.β * (M.PA s - M.c)) 0 := by
    intro x hx y hy
    rw [hval]
    obtain ⟨hx0, hx1⟩ := hx
    obtain ⟨hy0, hy1⟩ := hy
    set K := M.PA s - M.c
    have hg : -M.c + M.β * (y * K) ≤ max (-M.c + M.β * K) 0 := by
      rcases le_total 0 (M.β * K) with h | h
      · have : M.β * (y * K) ≤ M.β * K := by nlinarith
        exact le_trans (by linarith) (le_max_left _ _)
      · have : M.β * (y * K) ≤ 0 := by nlinarith
        exact le_trans (by linarith) (le_max_right _ _)
    rcases le_total 0 (-M.c + M.β * (y * K)) with h | h
    · nlinarith [le_max_right (-M.c + M.β * K) 0]
    · nlinarith [le_max_right (-M.c + M.β * K) 0]
  -- the maximizer
  have hatt : ∃ x ∈ Set.Icc (0 : ℝ) 1, ∃ y ∈ Set.Icc (0 : ℝ) 1,
      max (-M.c + M.β * (M.PA s - M.c)) 0 = M.stateValueA B s x y := by
    rcases le_total 0 (-M.c + M.β * (M.PA s - M.c)) with h | h
    · refine ⟨1, ⟨zero_le_one, le_rfl⟩, 1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      rw [hval, max_eq_left h]; ring
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, 0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      rw [hval, max_eq_right h]; ring
  refine ⟨⟨hatt, ?_⟩, ?_⟩
  · rintro v ⟨x, hx, y, hy, rfl⟩
    exact hub x hx y hy
  · intro A hE hp
    obtain ⟨x, hx, y, hy, hxy⟩ := hatt
    apply le_antisymm (hub _ (A.commit_mem s) _ (A.reveal_mem s))
    let A' : StratA S :=
      { commit := Function.update A.commit s x
        reveal := Function.update A.reveal s y
        commit_mem := by
          intro t
          by_cases ht : t = s
          · subst ht; simpa using hx
          · simpa [ht] using A.commit_mem t
        reveal_mem := by
          intro t
          by_cases ht : t = s
          · subst ht; simpa using hy
          · simpa [ht] using A.reveal_mem t }
    have h1 := hE.1 A'
    simp only [Model.payoffA] at h1
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ s)] at h1
    have hrest : ∑ t ∈ Finset.univ.erase s,
        M.p t * M.stateValueA B t (A'.commit t) (A'.reveal t) =
        ∑ t ∈ Finset.univ.erase s, M.p t * M.stateValueA B t (A.commit t) (A.reveal t) := by
      apply Finset.sum_congr rfl
      intro t ht
      have ht' : t ≠ s := Finset.ne_of_mem_erase ht
      simp [A', ht']
    rw [hrest] at h1
    have hs : M.stateValueA B s (A'.commit s) (A'.reveal s) = M.stateValueA B s x y := by
      simp [A']
    rw [hs, ← hxy] at h1
    have := le_of_sub_nonneg (sub_nonneg.mpr h1)
    nlinarith
