-- Prove2me | solution 1 for Kahana2026.eligible_of_turns
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T23:01:12.021958+00:00
-- url     : https://prove2.me/submissions/039ec877-5397-4945-b23c-5e5b5a6a6b74

import Mathlib
import Definitions.hex_c4.hex_d7.Def_Kahana2026_Defs
set_option autoImplicit false
set_option autoImplicit false
open Finset Kahana2026

namespace Kahana2026

theorem peak_nonneg {I : Type} [Fintype I] {m : ℕ} {A : Fin m → Type} [∀ t, Fintype (A t)]
    [∀ t, Nonempty (A t)] (u : I → (t : Fin m) → A t → ℝ) (hu : ∀ i t a, 0 ≤ u i t a)
    (i : I) (t : Fin m) : 0 ≤ peak u i t := by
  obtain ⟨a⟩ := (inferInstance : Nonempty (A t))
  exact le_trans (hu i t a) (Finset.le_sup' (u i t) (Finset.mem_univ a))

theorem le_peak {I : Type} [Fintype I] {m : ℕ} {A : Fin m → Type} [∀ t, Fintype (A t)]
    [∀ t, Nonempty (A t)] (u : I → (t : Fin m) → A t → ℝ) (i : I) (t : Fin m) (a : A t) :
    u i t a ≤ peak u i t :=
  Finset.le_sup' (u i t) (Finset.mem_univ a)

theorem rv_antitone {I : Type} [Fintype I] {m : ℕ} {A : Fin m → Type} [∀ t, Fintype (A t)]
    [∀ t, Nonempty (A t)] (u : I → (t : Fin m) → A t → ℝ) (hu : ∀ i t a, 0 ≤ u i t a)
    (i : I) : Antitone (rv u i) := by
  intro j k hjk
  unfold rv
  by_cases hk : k < m
  · have hj : j < m := lt_of_le_of_lt hjk hk
    rw [dif_pos hk, dif_pos hj]
    have := Tuple.monotone_sort (fun t => - peak u i t)
    have h2 := this (show (⟨j, hj⟩ : Fin m) ≤ ⟨k, hk⟩ from hjk)
    simp only [Function.comp_apply, neg_le_neg_iff] at h2
    exact h2
  · rw [dif_neg hk]
    by_cases hj : j < m
    · rw [dif_pos hj]; exact peak_nonneg u hu i _
    · rw [dif_neg hj]

/-- The top `h` issues of player `i` (as a finset of issues), for `h ≤ m`. -/
noncomputable def topSet {I : Type} [Fintype I] {m : ℕ} {A : Fin m → Type}
    [∀ t, Fintype (A t)] [∀ t, Nonempty (A t)] (u : I → (t : Fin m) → A t → ℝ) (i : I)
    (h : ℕ) (hh : h ≤ m) : Finset (Fin m) :=
  (Finset.univ : Finset (Fin h)).map
    ⟨fun x => ranking u i (Fin.castLE hh x), (ranking u i).injective.comp (Fin.castLE_injective hh)⟩

theorem topSet_card {I : Type} [Fintype I] {m : ℕ} {A : Fin m → Type}
    [∀ t, Fintype (A t)] [∀ t, Nonempty (A t)] (u : I → (t : Fin m) → A t → ℝ) (i : I)
    (h : ℕ) (hh : h ≤ m) : (topSet u i h hh).card = h := by
  simp [topSet]

theorem greedy_turns {I : Type} [Fintype I] {m : ℕ} {A : Fin m → Type}
    [∀ t, Fintype (A t)] [∀ t, Nonempty (A t)] (u : I → (t : Fin m) → A t → ℝ)
    (hu : ∀ i t a, 0 ≤ u i t a) (own : ℕ → I) :
    ∀ k, k ≤ m → ∃ g : Fin k → Fin m, Function.Injective g ∧
      ∀ j : Fin k, rv u (own j) j ≤ peak u (own j) (g j) := by
  intro k
  induction k with
  | zero => intro _; exact ⟨Fin.elim0, fun a => Fin.elim0 a, fun j => Fin.elim0 j⟩
  | succ k ih =>
    intro hk
    obtain ⟨g, hg, hgb⟩ := ih (Nat.le_of_succ_le hk)
    have hcard : (Finset.univ.image g).card < (topSet u (own k) (k + 1) hk).card := by
      rw [topSet_card]
      exact lt_of_le_of_lt (Finset.card_image_le.trans (by simp)) (Nat.lt_succ_self k)
    obtain ⟨t, ht, htn⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    have htv : rv u (own k) k ≤ peak u (own k) t := by
      unfold topSet at ht
      rw [Finset.mem_map] at ht
      obtain ⟨x, _, rfl⟩ := ht
      have hx : rv u (own k) x = peak u (own k) (ranking u (own k) (Fin.castLE hk x)) := by
        unfold rv; rw [dif_pos (lt_of_lt_of_le x.isLt hk)]; rfl
      simp only [Function.Embedding.coeFn_mk]
      rw [← hx]
      exact rv_antitone u hu (own k) (Nat.lt_succ_iff.1 x.isLt)
    refine ⟨Fin.snoc (α := fun _ => Fin m) g t, ?_, ?_⟩
    · rw [Fin.snoc_injective_iff]
      refine ⟨hg, ?_⟩
      rintro ⟨y, rfl⟩
      exact htn (Finset.mem_image_of_mem g (Finset.mem_univ y))
    · intro j
      refine Fin.lastCases ?_ (fun j => ?_) j
      · simp only [Fin.snoc_last, Fin.val_last]
        exact htv
      · simp only [Fin.snoc_castSucc, Fin.val_castSucc]
        exact hgb j

theorem realize_turns {I : Type} [Fintype I] {m : ℕ} {A : Fin m → Type}
    [∀ t, Fintype (A t)] [∀ t, Nonempty (A t)] (u : I → (t : Fin m) → A t → ℝ)
    (hu : ∀ i t a, 0 ≤ u i t a) (B : I → Finset ℕ) (hsub : ∀ i, B i ⊆ range m)
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j)) (hcover : ∀ k < m, ∃ i, k ∈ B i) :
    ∃ c : Outcome A, ∀ i, ∑ k ∈ B i, rv u i k ≤ util u i c := by
  classical
  have hI : m = 0 ∨ Nonempty I := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exact Or.inl h
    · obtain ⟨i, _⟩ := hcover 0 h; exact Or.inr ⟨i⟩
  rcases hI with hm0 | hne
  · subst hm0
    refine ⟨fun t => Fin.elim0 t, fun i => ?_⟩
    have : B i = ∅ := Finset.subset_empty.1 (by simpa using hsub i)
    simp [this, util]
  -- owner of each turn
  let own : ℕ → I := fun k => if h : k < m then Classical.choose (hcover k h) else Classical.arbitrary I
  have hown : ∀ i k, k ∈ B i → own k = i := by
    intro i k hk
    have hkm : k < m := Finset.mem_range.1 (hsub i hk)
    have hspec := Classical.choose_spec (hcover k hkm)
    simp only [own, dif_pos hkm]
    by_contra hne'
    exact Finset.disjoint_left.1 (hdisj _ _ hne') hspec hk
  obtain ⟨g, hg, hgb⟩ := greedy_turns u hu own m le_rfl
  have hbij : Function.Bijective g := Finite.injective_iff_bijective.1 hg
  let e : Fin m ≃ Fin m := Equiv.ofBijective g hbij
  -- a favourite alternative
  have hbest : ∀ i t, ∃ a : A t, u i t a = peak u i t := by
    intro i t
    obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ (u i t) Finset.univ_nonempty
    exact ⟨a, le_antisymm (le_peak u i t a) (Finset.sup'_le _ _ (fun b _ => ha b (Finset.mem_univ b)))⟩
  obtain ⟨c, hc⟩ : ∃ c : Outcome A, ∀ t, u (own (e.symm t)) t (c t) = peak u (own (e.symm t)) t :=
    ⟨fun t => Classical.choose (hbest (own (e.symm t)) t),
      fun t => Classical.choose_spec (hbest (own (e.symm t)) t)⟩
  refine ⟨c, fun i => ?_⟩
  have hce : ∀ x : Fin m, u (own x) (e x) (c (e x)) = peak u (own x) (e x) := by
    intro x
    have := hc (e x)
    rw [Equiv.symm_apply_apply] at this
    exact this
  calc ∑ k ∈ B i, rv u i k
      = ∑ x : Fin m, if (x : ℕ) ∈ B i then rv u i x else 0 := by
        rw [← Finset.sum_range (fun k => if k ∈ B i then rv u i k else 0), ← Finset.sum_filter]
        congr 1
        ext k
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨fun h => ⟨Finset.mem_range.1 (hsub i h), h⟩, fun h => h.2⟩
    _ ≤ ∑ x : Fin m, u i (e x) (c (e x)) := by
        apply Finset.sum_le_sum
        intro x _
        split_ifs with hx
        · have ho := hown i x hx
          have h1 := hgb x
          have h2 := hce x
          rw [ho] at h1 h2
          simp only [e, Equiv.ofBijective_apply] at h2 ⊢
          rw [h2]; exact h1
        · exact hu i _ _
    _ = util u i c := by
        unfold util
        exact Equiv.sum_comp e (fun t => u i t (c t))

theorem eligible_of_turns_arch {I : Type} [Fintype I] {m : ℕ} {A : Fin m → Type}
    [∀ t, Fintype (A t)] [∀ t, Nonempty (A t)] (u : I → (t : Fin m) → A t → ℝ)
    (hu : ∀ i t a, 0 ≤ u i t a) (B : I → Finset ℕ) (hsub : ∀ i, B i ⊆ range m)
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j)) (hcover : ∀ k < m, ∃ i, k ∈ B i)
    (hval : ∀ i, tau u i ≤ ∑ k ∈ B i, rv u i k) : ∃ c : Outcome A, Eligible u c := by
  obtain ⟨c, hc⟩ := realize_turns u hu B hsub hdisj hcover
  exact ⟨c, fun i => le_trans (hval i) (hc i)⟩

end Kahana2026

open Finset

set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open Kahana2026 in
theorem solution {I : Type} [Fintype I] {m : ℕ} {A : Fin m → Type}
    [∀ t, Fintype (A t)] [∀ t, Nonempty (A t)] (u : I → (t : Fin m) → A t → ℝ)
    (hu : ∀ i t a, 0 ≤ u i t a) (B : I → Finset ℕ) (hsub : ∀ i, B i ⊆ range m)
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j)) (hcover : ∀ k < m, ∃ i, k ∈ B i)
    (hval : ∀ i, tau u i ≤ ∑ k ∈ B i, rv u i k) : ∃ c : Outcome A, Eligible u c := by
  apply Kahana2026.eligible_of_turns_arch <;> assumption
