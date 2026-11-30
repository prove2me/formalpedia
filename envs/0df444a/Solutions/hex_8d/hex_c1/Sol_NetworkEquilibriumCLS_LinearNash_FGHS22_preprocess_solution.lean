-- Prove2me | solution 1 for NetworkEquilibriumCLS.LinearNash.FGHS22.preprocess_solution
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:00:22.590678+00:00
-- url     : https://prove2.me/submissions/9e37cdc6-8db5-4a26-8e8a-0f0024e9b642

import Mathlib
import Definitions.hex_5f.hex_43.Def_NetworkEquilibriumCLS_LinearNash_FGHS22Construction

open NetworkEquilibriumCLS.LinearNash.FGHS22

theorem solution (I : AbsInst) (hS1 : I.S 1 ≠ 1) :
    (∀ v, I.SolV v → I.P (I.S v) ≠ v ∨ (I.S (I.P v) ≠ v ∧ v ≠ 1)) ∧
    (∀ u, I.SolIter u → I.C (I.C u) < I.C u ∨ (u < I.C u ∧ I.C (I.C u) = I.C u)) := by
  refine ⟨fun v hv => ?_, fun u hu => ?_⟩
  · unfold AbsInst.SolV AbsInst.Sp AbsInst.Pp at hv
    rcases hv with ⟨rfl, h⟩ | ⟨hv1, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · left
      by_cases hc : I.S 1 ≠ 1 ∧ I.P (I.S 1) ≠ 1
      · exact hc.2
      · rw [if_neg hc] at h; exact absurd h hS1
    · left
      by_cases hc : I.S v ≠ v ∧ I.P (I.S v) ≠ v
      · exact hc.2
      · rw [if_neg hc] at h1
        by_cases hd : I.P v ≠ v ∧ I.S (I.P v) ≠ v
        · rw [if_pos hd] at h2; exact absurd rfl h2
        · rw [if_neg hd] at h2; rw [h1]; exact h2
    · right
      refine ⟨?_, hv1⟩
      by_cases hc : I.S v ≠ v ∧ I.P (I.S v) ≠ v
      · rw [if_pos hc] at h1; exact absurd rfl h1
      · rw [if_neg hc] at h1
        by_cases hd : I.P v ≠ v ∧ I.S (I.P v) ≠ v
        · exact hd.2
        · rw [if_neg hd] at h2; rw [h2]; exact h1
  · unfold AbsInst.SolIter AbsInst.Cp at hu
    obtain ⟨h1, h2⟩ := hu
    by_cases hc : I.C u < u
    · rw [if_pos hc] at h1; omega
    · rw [if_neg hc] at h1 h2
      by_cases hd : I.C (I.C u) < I.C u
      · left; exact hd
      · rw [if_neg hd] at h2; right; exact ⟨h1, h2⟩
