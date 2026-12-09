-- Prove2me | solution 1 for Strehler2026.time_reversal_literal_false
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T09:08:53.092+00:00
-- url     : https://prove2.me/submissions/1fa38f93-0bfe-4c6e-a20c-1834c9490386

import Definitions.hex_cc.hex_09.Def_Strehler2026_Defs
import Mathlib

open Strehler2026 in
theorem solution :
    ¬ ∀ (n : ℕ) (js : List ℕ) (S T : Position), (∀ A ∈ S, ∀ v ∈ A, 1 ≤ v ∧ v ≤ n) →
      StdRun js S T → StdRun js.reverse (sigma n T) (sigma n S) := by
  intro H
  have hmove : IsStdMoveAt 0 [({1, 3} : Multiset ℕ), {2, 2}] [({2, 1} : Multiset ℕ), {2, 3}] :=
    ⟨[], [], 1, 3, 2, 2, rfl, by norm_num, by norm_num, by norm_num, rfl, rfl⟩
  have hrun : StdRun [0] [({1, 3} : Multiset ℕ), {2, 2}] [({2, 1} : Multiset ℕ), {2, 3}] :=
    StdRun.cons hmove (StdRun.nil _)
  have hb : ∀ A ∈ [({1, 3} : Multiset ℕ), {2, 2}], ∀ v ∈ A, 1 ≤ v ∧ v ≤ 3 := by
    intro A hA v hv
    simp at hA
    rcases hA with rfl | rfl <;> simp at hv <;> omega
  have h2 := H 3 [0] _ _ hb hrun
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append] at h2
  rcases h2 with _ | ⟨hm, hr⟩
  cases hr
  obtain ⟨pre, post, l, h, l', h', hpre, hlh, hlh', hlt, hp, hq⟩ := hm
  rw [List.length_eq_zero_iff] at hpre
  subst hpre
  simp only [sigma, List.map_cons, List.map_nil, List.nil_append, List.cons.injEq] at hp hq
  obtain ⟨hp1, hp2, -⟩ := hp
  obtain ⟨hq1, hq2, -⟩ := hq
  have hl : l ∈ ({l, h} : Multiset ℕ) := by simp
  have hh : h ∈ ({h', h} : Multiset ℕ) := by simp
  have hl2 : l ∈ ({l', l} : Multiset ℕ) := by simp
  rw [← hp1] at hl
  rw [← hq2] at hh
  rw [← hq1] at hl2
  simp at hl hh hl2
  omega
