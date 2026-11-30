-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_20_affine_cover
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:45:39.195213+00:00
-- url     : https://prove2.me/submissions/b88b3d84-77ae-4687-8106-a0a801149135

import Mathlib

open Classical

theorem solution (m : ℕ) (W₁ W₂ : Submodule (ZMod 2) (Fin m → ZMod 2))
    (v₁ v₂ : Fin m → ZMod 2) (h₁ : W₁ ≠ ⊤) (h₂ : W₂ ≠ ⊤)
    (hcov : ∀ x : Fin m → ZMod 2, x - v₁ ∈ W₁ ∨ x - v₂ ∈ W₂) :
    (∀ x : Fin m → ZMod 2, ¬ (x - v₁ ∈ W₁ ∧ x - v₂ ∈ W₂)) ∧
      2 * Nat.card W₁ = 2 ^ m ∧ 2 * Nat.card W₂ = 2 ^ m := by
  have hV : Nat.card (Fin m → ZMod 2) = 2 ^ m := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  -- a proper subspace has at most half the points
  have half : ∀ W : Submodule (ZMod 2) (Fin m → ZMod 2), W ≠ ⊤ → 2 * Nat.card W ≤ 2 ^ m := by
    intro W hW
    have hd : Nat.card W ∣ 2 ^ m := by
      rw [← hV]; exact AddSubgroup.card_addSubgroup_dvd_card W.toAddSubgroup
    obtain ⟨k, hk, hk'⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hd
    have hne : Nat.card W ≠ 2 ^ m := by
      intro h
      apply hW
      have : W.toAddSubgroup = ⊤ := AddSubgroup.eq_top_of_card_eq _ (by rw [hV]; exact h)
      ext x; constructor
      · intro _; trivial
      · intro _; have : x ∈ W.toAddSubgroup := by rw [this]; trivial
        exact this
    have hkm : k < m := by
      rcases lt_or_eq_of_le hk with h | h
      · exact h
      · exact absurd (by rw [hk', h]) hne
    rw [hk', ← pow_succ']
    exact Nat.pow_le_pow_right (by norm_num) hkm
  -- each coset has the cardinality of its direction
  have coset : ∀ (W : Submodule (ZMod 2) (Fin m → ZMod 2)) (v : Fin m → ZMod 2),
      (Finset.univ.filter (fun x => x - v ∈ W)).card = Nat.card W := by
    intro W v
    rw [← Fintype.card_subtype]
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.subtypeEquiv (Equiv.subRight v) (fun x => Iff.rfl))
  set S₁ := Finset.univ.filter (fun x : Fin m → ZMod 2 => x - v₁ ∈ W₁)
  set S₂ := Finset.univ.filter (fun x : Fin m → ZMod 2 => x - v₂ ∈ W₂)
  have hU : S₁ ∪ S₂ = Finset.univ := by
    ext x; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    simpa using hcov x
  have hcard := Finset.card_union_add_card_inter S₁ S₂
  rw [hU, Finset.card_univ, ← Nat.card_eq_fintype_card, hV, coset, coset] at hcard
  have a1 := half W₁ h₁
  have a2 := half W₂ h₂
  have hI : (S₁ ∩ S₂).card = 0 := by omega
  refine ⟨?_, by omega, by omega⟩
  intro x hx
  have : x ∈ S₁ ∩ S₂ := by
    simp only [S₁, S₂, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]; exact hx
  rw [Finset.card_eq_zero] at hI
  rw [hI] at this; simp at this
