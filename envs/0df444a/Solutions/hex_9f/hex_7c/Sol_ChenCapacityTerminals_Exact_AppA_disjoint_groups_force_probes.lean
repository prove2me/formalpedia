-- Prove2me | solution 1 for ChenCapacityTerminals.Exact.AppA.disjoint_groups_force_probes
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:21:49.818254+00:00
-- url     : https://prove2.me/submissions/77be1779-5802-4cc9-bdc3-2e0477328705

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

theorem solution (V : Finset ℕ) (groups : List (Finset ℕ)) (gl : List ℕ) (hG : Greedy V groups gl)
    (D : Finset (Finset ℕ)) (hD : ∀ g ∈ D, g ∈ groups) (hdisj : (D : Set (Finset ℕ)).PairwiseDisjoint id) :
    -- greedy terminates only when every group contains a selected vertex ...
    (∀ g ∈ groups, ∃ v ∈ gl, v ∈ g) ∧
    -- ... so pairwise disjoint groups force at least as many distinct selections ...
    D.card ≤ gl.toFinset.card ∧
    -- ... and d/64 private pairs with sixteen disjoint groups each force d/4 probes
    (∀ d : ℕ, D.card = 16 * (d / 64) → 64 ∣ d → d / 4 ≤ gl.toFinset.card) := by
  classical
  have hcov : ∀ (gl : List ℕ) (groups : List (Finset ℕ)), Greedy V groups gl →
      ∀ g ∈ groups, ∃ v ∈ gl, v ∈ g := by
    intro gl
    induction gl with
    | nil => intro groups h g hg; simp only [Greedy] at h; subst h; simp at hg
    | cons v rest ih =>
      intro groups h g hg
      obtain ⟨_, _, _, hrest⟩ := h
      by_cases hvg : v ∈ g
      · exact ⟨v, List.mem_cons_self, hvg⟩
      · obtain ⟨w, hw, hwg⟩ := ih _ hrest g (List.mem_filter.mpr ⟨hg, by simpa using hvg⟩)
        exact ⟨w, List.mem_cons_of_mem _ hw, hwg⟩
  have h1 := hcov gl groups hG
  have hcard : D.card ≤ gl.toFinset.card := by
    let f : Finset ℕ → ℕ := fun g => if h : g ∈ groups then Classical.choose (h1 g h) else 0
    have hf : ∀ g ∈ D, f g ∈ gl ∧ f g ∈ g := by
      intro g hg
      have hg' := hD g hg
      simp only [f, dif_pos hg']
      exact Classical.choose_spec (h1 g hg')
    apply Finset.card_le_card_of_injOn f
    · intro g hg; exact List.mem_toFinset.mpr (hf g hg).1
    · intro g1 hg1 g2 hg2 heq
      by_contra hne
      have := hdisj hg1 hg2 hne
      simp only [Function.onFun, id] at this
      exact Finset.disjoint_left.mp this (hf g1 hg1).2 (heq ▸ (hf g2 hg2).2)
  refine ⟨h1, hcard, ?_⟩
  intro d hDc h64
  obtain ⟨j, rfl⟩ := h64
  have : 64 * j / 64 = j := by omega
  have h4 : 64 * j / 4 = 16 * j := by omega
  rw [this] at hDc
  omega
