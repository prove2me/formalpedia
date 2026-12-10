-- Prove2me | solution 1 for Dangalchev2026.thm12
-- status  : ACCEPTED   (prove)
-- author  : @mambocab
-- created : 2026-12-10T11:21:29.15883+00:00
-- url     : https://prove2.me/submissions/6d12da40-2539-4d28-9bfd-85fdf0440296

import Definitions.hex_9f.hex_60.Def_Dangalchev2026_Defs
import Theorems.hex_6b.hex_c1.Thm_Dangalchev2026_thm2
import Mathlib

/-
Proof found and written by AI agents (Claude); machine-checked by Lean, not reviewed by a
mathematician. Thank you to the human verifier.
Style: ponytail (https://github.com/DietrichGebert/ponytail); comments follow the ethos of
LLM UI Smells (https://gist.github.com/birep/bb865b2799d3f86d55fde62d7911afbb).
-/

namespace Dangalchev2026

/-- If `edist ≤ 2` then equal, adjacent, or joined by a 2-path. -/
theorem edist_two_cases {W : Type*} (H : SimpleGraph W) (x y : W) (h : H.edist x y ≤ 2) :
    x = y ∨ H.Adj x y ∨ ∃ w, H.Adj x w ∧ H.Adj w y := by
  lift H.edist x y to ℕ using ne_top_of_le_ne_top (by simp) h with k hk
  have : k ≤ 2 := by exact_mod_cast h
  interval_cases k
  · exact Or.inl (SimpleGraph.edist_eq_zero_iff.1 hk.symm)
  · exact Or.inr (Or.inl (SimpleGraph.edist_eq_one_iff_adj.1 hk.symm))
  · obtain ⟨p, hp⟩ := SimpleGraph.exists_walk_of_edist_eq_coe hk.symm
    cases p with
    | cons h1 p => cases p with
      | cons h2 p => cases p with
        | nil => exact Or.inr (Or.inr ⟨_, h1, h2⟩)
        | cons => simp at hp
      | nil => simp at hp
    | nil => simp at hp

theorem two_le_edist {W : Type*} (H : SimpleGraph W) (x y : W) (hne : x ≠ y) (hadj : ¬ H.Adj x y) :
    2 ≤ H.edist x y := by
  by_contra h
  rw [not_le] at h
  lift H.edist x y to ℕ using h.ne_top with k hk
  have : k < 2 := by exact_mod_cast h
  interval_cases k
  · exact hne (SimpleGraph.edist_eq_zero_iff.1 hk.symm)
  · exact hadj (SimpleGraph.edist_eq_one_iff_adj.1 hk.symm)

theorem edist_le_two {W : Type*} (H : SimpleGraph W) {x y z : W} (h1 : H.Adj x y) (h2 : H.Adj y z) :
    H.edist x z ≤ 2 :=
  (SimpleGraph.edist_le (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 .nil))).trans (by simp)

end Dangalchev2026

open Dangalchev2026 SimpleGraph in
theorem solution (n : ℕ) (hn : 5 ≤ n) :
    closeness (compPrism (cycleGraph n)) = (9 * (n : ℚ) ^ 2 + 3 * n) / 8 := by
  -- `(u - v).val = k` as linear arithmetic on the underlying numbers
  have hsub : ∀ (u v : Fin n) (k : ℕ), k < n →
      ((u - v).val = k ↔ u.1 = v.1 + k ∨ u.1 + n = v.1 + k) := by
    intro u v k hk
    rw [Fin.val_sub]
    by_cases h : v.1 ≤ u.1
    · rw [show n - v.1 + u.1 = (u.1 - v.1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
  have hadj : ∀ u v : Fin n, (cycleGraph n).Adj u v ↔
      (u.1 = v.1 + 1 ∨ u.1 + n = v.1 + 1) ∨ (v.1 = u.1 + 1 ∨ v.1 + n = u.1 + 1) := by
    intro u v
    rw [cycleGraph_adj', hsub u v 1 (by omega), hsub v u 1 (by omega)]
  have hd : ∀ u v : Fin n, (cycleGraph n).edist u v = 2 ↔
      (u.1 = v.1 + 2 ∨ u.1 + n = v.1 + 2) ∨ (v.1 = u.1 + 2 ∨ v.1 + n = u.1 + 2) := by
    intro u v
    constructor
    · intro h
      have hne : u.1 ≠ v.1 := fun h' => by simp [Fin.ext h'] at h
      rcases edist_two_cases _ u v h.le with h1 | h1 | ⟨w, h1, h2⟩
      · simp [h1] at h
      · simp [edist_eq_one_iff_adj.2 h1] at h
      · rw [hadj] at h1 h2
        omega
    · intro h
      have hne : u ≠ v := fun h' => by subst h'; omega
      refine le_antisymm ?_ (two_le_edist _ _ _ hne (by rw [hadj]; omega))
      rcases h with h | h
      · exact edist_le_two _ (y := ⟨if v.1 + 1 < n then v.1 + 1 else 0, by split_ifs <;> omega⟩)
          (by rw [hadj]; dsimp only; split_ifs <;> omega)
          (by rw [hadj]; dsimp only; split_ifs <;> omega)
      · exact edist_le_two _ (y := ⟨if u.1 + 1 < n then u.1 + 1 else 0, by split_ifs <;> omega⟩)
          (by rw [hadj]; dsimp only; split_ifs <;> omega)
          (by rw [hadj]; dsimp only; split_ifs <;> omega)
  have hdc : ∀ u v : Fin n, (cycleGraph n)ᶜ.edist u v = 2 ↔
      (u.1 = v.1 + 1 ∨ u.1 + n = v.1 + 1) ∨ (v.1 = u.1 + 1 ∨ v.1 + n = u.1 + 1) := by
    -- a cycle-adjacent pair `a, a + 1` is joined by a 2-path in the complement through `a + 3`
    have pc : ∀ a b : Fin n, (b.1 = a.1 + 1 ∨ b.1 + n = a.1 + 1) →
        (cycleGraph n)ᶜ.edist a b ≤ 2 := by
      intro a b hab
      exact edist_le_two _
        (y := ⟨if a.1 + 3 < n then a.1 + 3 else a.1 + 3 - n, by split_ifs <;> omega⟩)
        (by simp only [compl_adj, hadj, ne_eq, Fin.ext_iff]; split_ifs <;> omega)
        (by simp only [compl_adj, hadj, ne_eq, Fin.ext_iff]; split_ifs <;> omega)
    intro u v
    constructor
    · intro h
      by_contra hc
      have hne : u ≠ v := fun h' => by subst h'; simp at h
      have : (cycleGraph n)ᶜ.Adj u v := by rw [compl_adj, hadj]; exact ⟨hne, hc⟩
      simp [edist_eq_one_iff_adj.2 this] at h
    · intro h
      refine le_antisymm ?_ (two_le_edist _ _ _ ?_ ?_)
      · rcases h with h | h
        · rw [SimpleGraph.edist_comm]; exact pc v u h
        · exact pc u v h
      · rintro rfl; omega
      · simp only [compl_adj, hadj]; tauto
  -- number of ordered pairs at cyclic distance `k`
  have cnt : ∀ k, 0 < k → 2 * k < n → ∑ u : Fin n, ∑ v : Fin n,
      (if (u.1 = v.1 + k ∨ u.1 + n = v.1 + k) ∨ (v.1 = u.1 + k ∨ v.1 + n = u.1 + k)
        then 1 else 0 : ℕ) = 2 * n := by
    intro k hk hkn
    have h1 : ∑ u : Fin n, ∑ v : Fin n,
        (if u.1 = v.1 + k ∨ u.1 + n = v.1 + k then 1 else 0 : ℕ) = n := by
      have : ∀ u : Fin n, ∑ v : Fin n,
          (if u.1 = v.1 + k ∨ u.1 + n = v.1 + k then 1 else 0 : ℕ) = 1 := by
        intro u
        refine (Finset.sum_eq_single
          (⟨if k ≤ u.1 then u.1 - k else u.1 + n - k, by split_ifs <;> omega⟩ : Fin n)
          (fun v _ hv => if_neg ?_) (by simp)).trans (if_pos ?_)
        · simp only [ne_eq, Fin.ext_iff] at hv
          split_ifs at hv <;> omega
        · dsimp only
          split_ifs <;> omega
      simp [this]
    have h2 : ∀ u v : Fin n,
        (if (u.1 = v.1 + k ∨ u.1 + n = v.1 + k) ∨ (v.1 = u.1 + k ∨ v.1 + n = u.1 + k)
          then 1 else 0 : ℕ) =
        (if u.1 = v.1 + k ∨ u.1 + n = v.1 + k then 1 else 0) +
          (if v.1 = u.1 + k ∨ v.1 + n = u.1 + k then 1 else 0) := by
      intro u v
      split_ifs <;> omega
    simp only [h2, Finset.sum_add_distrib, h1]
    rw [Finset.sum_comm, h1]
    ring
  have key : ∀ k, 0 < k → 2 * k < n → ∀ H : SimpleGraph (Fin n),
      (∀ u v, H.edist u v = 2 ↔
        (u.1 = v.1 + k ∨ u.1 + n = v.1 + k) ∨ (v.1 = u.1 + k ∨ v.1 + n = u.1 + k)) →
      ∑ u, (n2 H u : ℚ) = 2 * n := by
    intro k hk hkn H hH
    have : ∑ u, n2 H u = 2 * n := by
      rw [← cnt k hk hkn]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [n2, Finset.card_filter, hH]
    rw [← Nat.cast_sum, this]
    push_cast
    ring
  rw [thm2, key 2 (by norm_num) (by omega) _ hd, key 1 (by norm_num) (by omega) _ hdc]
  simp only [Fintype.card_fin]
  ring
