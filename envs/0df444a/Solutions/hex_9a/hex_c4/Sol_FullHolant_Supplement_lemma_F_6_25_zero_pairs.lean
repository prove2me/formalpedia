-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_25_zero_pairs
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:07:13.462954+00:00
-- url     : https://prove2.me/submissions/9086c7d9-6818-4dd2-a789-f4d9c4745ba8

import Mathlib

set_option autoImplicit false

theorem solution
    {n : ℕ} (N : ℕ) (hN : 2 ≤ N) (f : (Fin n → Bool) → ℂ) :
    (∀ i j : Fin n, i ≠ j →
      ((∀ s : ℂ, s ^ N = 1 → ∀ x : Fin n → Bool,
          f (Function.update (Function.update x i false) j false) -
            s * f (Function.update (Function.update x i true) j true) = 0) ↔
        (∀ x, f x ≠ 0 → x i ≠ x j))) ∧
    ((∃ x, f x ≠ 0) → ∀ i j k : Fin n,
      (∀ x, f x ≠ 0 → x i ≠ x j) → (∀ x, f x ≠ 0 → x j ≠ x k) → ¬ (∀ x, f x ≠ 0 → x i ≠ x k)) ∧
    (∀ i j k l : Fin n,
      (∀ x, f x ≠ 0 → x i ≠ x j) → (∀ x, f x ≠ 0 → x j ≠ x k) → (∀ x, f x ≠ 0 → x k ≠ x l) →
        (∀ x, f x ≠ 0 → x i ≠ x l)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    constructor
    · intro h x hx
      have hprim := Complex.isPrimitiveRoot_exp N (by omega)
      set ζ := Complex.exp (2 * Real.pi * Complex.I / N)
      have hz1 : ζ ≠ 1 := by
        intro e; have := hprim.pow_inj (i := 1) (j := 0) (by omega) (by omega)
        simp at this; exact this (by simpa using e)
      have hA : ∀ y : Fin n → Bool, f (Function.update (Function.update y i false) j false) = 0 ∧
          f (Function.update (Function.update y i true) j true) = 0 := by
        intro y
        have e1 := h 1 (one_pow N) y
        have e2 := h ζ hprim.pow_eq_one y
        have hB : f (Function.update (Function.update y i true) j true) = 0 := by
          have : (1 - ζ) * f (Function.update (Function.update y i true) j true) = 0 := by
            linear_combination e2 - e1
          exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (Ne.symm hz1))
        refine ⟨?_, hB⟩
        rw [hB] at e1; simpa using e1
      intro hxe
      have hx' : ∀ b : Bool, x i = b → x = Function.update (Function.update x i b) j b := by
        intro b hb
        funext k
        by_cases hkj : k = j
        · subst hkj; simp [← hxe, hb]
        · by_cases hki : k = i
          · subst hki; simp [hkj, hb]
          · simp [hkj, hki]
      cases hb : x i
      · rw [hx' false hb] at hx; exact hx (hA x).1
      · rw [hx' true hb] at hx; exact hx (hA x).2
    · intro h s _ x
      have z0 : f (Function.update (Function.update x i false) j false) = 0 := by
        by_contra hne
        exact h _ hne (by simp [Function.update_apply, hij, Ne.symm hij])
      have z1 : f (Function.update (Function.update x i true) j true) = 0 := by
        by_contra hne
        exact h _ hne (by simp [Function.update_apply, hij, Ne.symm hij])
      rw [z0, z1]; ring
  · rintro ⟨x, hx⟩ i j k h1 h2 h3
    have a := h1 x hx; have b := h2 x hx; have c := h3 x hx
    revert a b c; cases x i <;> cases x j <;> cases x k <;> simp
  · intro i j k l h1 h2 h3 x hx
    have a := h1 x hx; have b := h2 x hx; have c := h3 x hx
    revert a b c; cases x i <;> cases x j <;> cases x k <;> cases x l <;> simp
