-- Prove2me | solution 1 for LefebvreVariations.cap_set_bound_le_eight
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T13:43:59.605392+00:00
-- url     : https://prove2.me/submissions/2bf51849-c8fe-4a0c-a74c-e0bd6a99827a

import Mathlib

/-!
Informal proof. If `A` is empty there is nothing to show. Otherwise fix `x ∈ A` and let
`φ y = -x - y`. In `F_3^n`, `φ y = y` iff `y = x`, and `φ y = x` iff `y = x`. For `y ∈ A \ {x}`,
`φ y ∉ A`: otherwise `x + y + φ y = 0` and the cap condition gives `x = y`. So `A \ {x}` and its
image under the injective map `φ` are disjoint subsets of `F_3^n \ {x}`, whence
`2 (|A| - 1) ≤ 3^n - 1`, i.e. `2 |A| ≤ 3^n + 1`. For `1 ≤ n ≤ 8`, `(3^n + 1) / 2 ≤ 2.756^n`
by `norm_num` (tightest at `n = 8`: `3281 ≤ 3328.38…`).
-/

theorem cap_two_mul_card_le (n : ℕ) (A : Finset (Fin n → ZMod 3))
    (hcap : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y + z = 0 → x = y) :
    2 * A.card ≤ 3 ^ n + 1 := by
  rcases A.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · simp [h]
  set A' := A.erase x with hA'
  set φ : (Fin n → ZMod 3) → (Fin n → ZMod 3) := fun y => -x - y with hφ
  have hinj : Function.Injective φ := by
    intro a b h; simpa [hφ] using h
  have hfix : ∀ y, φ y = x → y = x := by
    intro y h
    funext i
    have hi := congrFun h i
    simp only [hφ, Pi.sub_apply, Pi.neg_apply] at hi
    revert hi
    generalize x i = a
    generalize y i = b
    revert a b
    decide
  have hdisj : Disjoint A' (A'.image φ) := by
    rw [Finset.disjoint_left]
    intro y hy hy'
    obtain ⟨y', hy'A, hyy⟩ := Finset.mem_image.1 hy'
    have hy'1 := Finset.mem_erase.1 hy'A
    have hy1 := Finset.mem_erase.1 hy
    have := hcap x hx y' hy'1.2 y hy1.2 (by rw [← hyy]; simp only [hφ]; abel)
    exact hy'1.1 this.symm
  have hsub : A' ∪ A'.image φ ⊆ Finset.univ.erase x := by
    intro y hy
    rw [Finset.mem_erase]
    refine ⟨?_, Finset.mem_univ _⟩
    rcases Finset.mem_union.1 hy with h | h
    · exact (Finset.mem_erase.1 h).1
    · obtain ⟨y', hy'A, hyy⟩ := Finset.mem_image.1 h
      intro hyx
      exact (Finset.mem_erase.1 hy'A).1 (hfix y' (hyy.trans hyx))
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ hinj,
    Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ] at hc
  have hcu : Fintype.card (Fin n → ZMod 3) = 3 ^ n := by simp [ZMod.card]
  rw [hcu] at hc
  have hA'c : A'.card + 1 = A.card := Finset.card_erase_add_one hx
  have : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by norm_num)
  omega

theorem solution (n : ℕ) (hn : 1 ≤ n) (hn8 : n ≤ 8)
    (A : Finset (Fin n → ZMod 3))
    (hcap : ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y + z = 0 → x = y) :
    (A.card : ℝ) ≤ 2.756 ^ n := by
  have h := cap_two_mul_card_le n A hcap
  have hr : (2 : ℝ) * A.card ≤ 3 ^ n + 1 := by exact_mod_cast h
  interval_cases n <;> norm_num at hr ⊢ <;> linarith
