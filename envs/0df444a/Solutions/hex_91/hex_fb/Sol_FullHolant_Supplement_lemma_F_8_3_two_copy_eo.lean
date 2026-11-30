-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_8_3_two_copy_eo
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:56:39.921659+00:00
-- url     : https://prove2.me/submissions/f637a157-18e6-44fa-a217-a20d6ff67ea9

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Card
import Mathlib.Logic.Equiv.Fintype

theorem solution :
    (∀ (x y : Fin 6 → Bool) (A B : Finset (Fin 6)) (π : Fin 6 ≃ Fin 6),
      A.card = 2 → B.card = 2 → (∀ r, r ∉ A → π r ∉ B) →
      (Finset.univ.filter (fun i => x i = true)).card = 3 →
      (Finset.univ.filter (fun i => y i = true)).card = 3 →
      (∀ r, r ∉ A → y (π r) = !x r) →
      (A.filter (fun i => x i = true)).card + (B.filter (fun i => y i = true)).card = 2) ∧
    ((Finset.univ : Finset (Fin 6)).powersetCard 2).card = 15 ∧
    Fintype.card (Fin 4 ≃ Fin 4) = 24 ∧ 15 ^ 2 * Nat.factorial 4 = 5400 ∧
    (∀ (x : Fin 6 → Bool), (Finset.univ.filter (fun i => x i = true)).card = 3 →
      ∀ S : Finset (Fin 6), S.card = 4 → ¬ ∀ i ∈ S, ∀ j ∈ S, x i = x j) := by
  refine ⟨?_, by decide, ?_, by decide, ?_⟩
  rotate_left 1
  · exact (Fintype.card_perm (α := Fin 4)).trans (by rw [Fintype.card_fin]; decide)
  rotate_left 1
  · intro x y A B π hA hB hπ hx hy hpair
    have split : ∀ (S : Finset (Fin 6)) (z : Fin 6 → Bool),
        (S.filter (fun i => z i = true)).card + (Sᶜ.filter (fun i => z i = true)).card =
          (Finset.univ.filter (fun i => z i = true)).card := by
      intro S z
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter disjoint_compl_right),
        ← Finset.filter_union, Finset.union_compl]
    have sx := split A x
    have sy := split B y
    have hAc : Aᶜ.card = 4 := by rw [Finset.card_compl, hA]; rfl
    have hBc : Bᶜ.card = 4 := by rw [Finset.card_compl, hB]; rfl
    have hmap : Aᶜ.map π.toEmbedding = Bᶜ := by
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        rw [Finset.mem_map] at hz
        obtain ⟨r, hr, rfl⟩ := hz
        rw [Finset.mem_compl] at hr ⊢
        exact hπ r hr
      · rw [Finset.card_map, hAc, hBc]
    have hyB : (Bᶜ.filter (fun i => y i = true)).card =
        (Aᶜ.filter (fun i => x i = false)).card := by
      rw [← hmap, Finset.filter_map, Finset.card_map]
      congr 1
      apply Finset.filter_congr
      intro r hr
      rw [Finset.mem_compl] at hr
      simp only [Function.comp_apply, Equiv.coe_toEmbedding, hpair r hr]
      cases x r <;> simp
    have hxA := Finset.card_filter_add_card_filter_not (s := Aᶜ) (fun i => x i = true)
    have hneg : (Aᶜ.filter (fun i => ¬ x i = true)) = Aᶜ.filter (fun i => x i = false) := by
      apply Finset.filter_congr; intro r _; simp
    rw [hneg, hAc] at hxA
    omega
  · intro x hx S hS hall
    by_cases h0 : ∃ i ∈ S, x i = true
    · obtain ⟨i, hi, hxi⟩ := h0
      have hsub : S ⊆ Finset.univ.filter (fun i => x i = true) := by
        intro j hj; simp [← hall i hi j hj, hxi]
      have := Finset.card_le_card hsub
      omega
    · push Not at h0
      have hsub : S ⊆ (Finset.univ.filter (fun i => x i = true))ᶜ := by
        intro j hj; simp [h0 j hj]
      have := Finset.card_le_card hsub
      rw [Finset.card_compl, hx] at this
      simp at this
      omega
