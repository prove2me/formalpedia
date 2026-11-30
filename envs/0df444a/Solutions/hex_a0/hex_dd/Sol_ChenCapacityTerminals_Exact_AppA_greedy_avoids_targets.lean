-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.AppA.greedy_avoids_targets
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:10:17.371614+00:00
-- url     : https://prove2.me/submissions/f0a7d210-5ff1-4b64-9937-94a9530f6a94

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

theorem solution (V T : Finset ℕ) (groups : List (Finset ℕ)) (gl : List ℕ) (c k : ℕ) (hck : c < k)
    (hG : Greedy V groups gl)
    -- any target vertex lies in at most c groups in total ...
    (hT : ∀ t ∈ T, uncoveredCount groups t ≤ c)
    -- ... while every group meeting T contains a non-target anchor a ∈ V that lies in at least k
    -- groups made of a and target vertices only
    (hA : ∀ g ∈ groups, ∀ t ∈ T, t ∈ g → ∃ a ∈ V, a ∉ T ∧ a ∈ g ∧
      k ≤ (groups.filter fun g' => a ∈ g' ∧ g' ⊆ insert a T).length) :
    -- then greedy never selects a target vertex
    ∀ v ∈ gl, v ∉ T := by
  classical
  induction gl generalizing groups with
  | nil => intro v hv; simp at hv
  | cons v rest ih =>
    obtain ⟨_, hpos, hmax, hrest⟩ := hG
    have hvT : v ∉ T := by
      intro hvT
      unfold uncoveredCount at hpos
      obtain ⟨g, hg⟩ := List.exists_mem_of_length_pos hpos
      rw [List.mem_filter] at hg
      have hvg : v ∈ g := by simpa using hg.2
      obtain ⟨a, haV, _, _, hk⟩ := hA g hg.1 v hvT hvg
      have h1 : (groups.filter fun g' => a ∈ g' ∧ g' ⊆ insert a T).length ≤
          uncoveredCount groups a := by
        unfold uncoveredCount
        rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
        exact List.countP_mono_left (by intro x _ hx; simp only [decide_eq_true_eq] at hx ⊢; exact hx.1)
      have h2 := hmax a haV
      have h3 := hT v hvT
      omega
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hvT
    refine ih (groups.filter fun g => v ∉ g) hrest ?_ ?_ w hw
    · intro t ht
      have := hT t ht
      unfold uncoveredCount at this ⊢
      rw [← List.countP_eq_length_filter] at this
      rw [← List.countP_eq_length_filter, List.countP_filter]
      refine le_trans (List.countP_mono_left ?_) this
      intro x _ hx; simp only [Bool.and_eq_true, decide_eq_true_eq] at hx ⊢; exact hx.1
    · intro g hg t ht htg
      rw [List.mem_filter] at hg
      have hvg : v ∉ g := by simpa using hg.2
      obtain ⟨a, haV, haT, hag, hk⟩ := hA g hg.1 t ht htg
      have hav : a ≠ v := fun h => hvg (h ▸ hag)
      refine ⟨a, haV, haT, hag, le_trans hk ?_⟩
      rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter, List.countP_filter]
      refine List.countP_mono_left ?_
      intro x _ hx
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hx ⊢
      refine ⟨hx, ?_⟩
      intro hvx
      have := hx.2 hvx
      rw [Finset.mem_insert] at this
      rcases this with h | h
      · exact hav h.symm
      · exact hvT h
