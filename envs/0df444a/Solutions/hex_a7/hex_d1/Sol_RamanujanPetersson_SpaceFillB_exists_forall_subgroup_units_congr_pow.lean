-- Prove2me | solution 1 for RamanujanPetersson.SpaceFillB.exists_forall_subgroup_units_congr_pow
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-16T18:55:23.990765+00:00
-- url     : https://prove2.me/submissions/6d68dc8f-54ac-4c9d-b7df-151ed54a5f11

import Mathlib
set_option autoImplicit false

namespace SFBAux

section Pink

variable {A : Type*} [Ring A]

/-- `(1 + y) ^ n = 1 + n y + y ^ 2 Q` in any ring. -/
theorem one_add_pow_eq (y : A) (n : ℕ) : ∃ Q : A, (1 + y) ^ n = 1 + (n : A) * y + y * y * Q := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨Q, hQ⟩ := ih
    refine ⟨(n : A) + Q * (1 + y), ?_⟩
    have h : (n : A) * y * y = y * y * (n : A) := by
      rw [mul_assoc, (Nat.cast_commute n (y * y)).eq]
    rw [pow_succ, hQ, Nat.cast_succ, mul_add (y * y), ← h]
    noncomm_ring

/-- The `l`-th power of `1 + l ^ m X` is `1 + l ^ (m + 1) X'` with `X' = X` modulo `l`, for `m ≥ 2`. -/
theorem one_add_pow_mul_pow (l m : ℕ) (hm : 2 ≤ m) (X : A) :
    ∃ Z : A, (1 + (l : A) ^ m * X) ^ l = 1 + (l : A) ^ (m + 1) * (X + (l : A) * Z) := by
  obtain ⟨Q, hQ⟩ := one_add_pow_eq ((l : A) ^ m * X) l
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hm
  refine ⟨(l : A) ^ c * (X * X * Q), ?_⟩
  have hc : X * (l : A) ^ (2 + c) = (l : A) ^ (2 + c) * X := ((Nat.cast_commute l X).pow_left _).eq.symm
  rw [hQ, mul_add, ← add_assoc]
  congr 1
  · rw [← mul_assoc, ← pow_succ']
  · calc (l : A) ^ (2 + c) * X * ((l : A) ^ (2 + c) * X) * Q
        = (l : A) ^ (2 + c) * (X * (l : A) ^ (2 + c)) * X * Q := by noncomm_ring
      _ = (l : A) ^ (2 + c) * (l : A) ^ (2 + c) * (X * X * Q) := by rw [hc]; noncomm_ring
      _ = (l : A) ^ (2 + c + 1) * ((l : A) * ((l : A) ^ c * (X * X * Q))) := by
        have e : (l : A) ^ (2 + c) * (l : A) ^ (2 + c) = (l : A) ^ (2 + c + 1) * ((l : A) * (l : A) ^ c) := by
          rw [← pow_succ', ← pow_add, ← pow_add]
          congr 1
          omega
        rw [e]
        simp only [mul_assoc]

/-- The classes `φ X` of the `X` with `1 + l ^ m X ∈ K`. -/
def grSet {S : Type*} (φ : A → S) (l : ℕ) (K : Subgroup Aˣ) (m : ℕ) : Set S :=
  {x | ∃ (X : A) (k : Aˣ), k ∈ K ∧ (k : A) = 1 + (l : A) ^ m * X ∧ φ X = x}

variable {S : Type*} {φ : A → S} {l : ℕ}

theorem grSet_mono_succ (hφ : ∀ X Y : A, φ X = φ Y ↔ ∃ Z, X = Y + (l : A) * Z) (K : Subgroup Aˣ) {m : ℕ}
    (hm : 2 ≤ m) : grSet φ l K m ⊆ grSet φ l K (m + 1) := by
  rintro x ⟨X, k, hk, hkX, rfl⟩
  obtain ⟨Z, hZ⟩ := one_add_pow_mul_pow l m hm X
  exact ⟨X + (l : A) * Z, k ^ l, K.pow_mem hk l, by rw [Units.val_pow_eq_pow_val, hkX, hZ], (hφ _ _).2 ⟨Z, rfl⟩⟩

/-- The chain `grSet φ l K m` is constant from some `m0 ≥ 2` on. -/
theorem exists_grSet_const [Finite S] (hφ : ∀ X Y : A, φ X = φ Y ↔ ∃ Z, X = Y + (l : A) * Z) (K : Subgroup Aˣ) :
    ∃ m0, 2 ≤ m0 ∧ ∀ m, m0 ≤ m → grSet φ l K m = grSet φ l K m0 := by
  obtain ⟨a, ha⟩ := WellFoundedGT.monotone_chain_condition
    ⟨fun m => grSet φ l K (m + 2), monotone_nat_of_le_succ fun m => grSet_mono_succ hφ K (Nat.le_add_left 2 m)⟩
  refine ⟨a + 2, Nat.le_add_left 2 a, fun m hm => ?_⟩
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hm
  have h := ha (a + c) (Nat.le_add_right a c)
  have e : a + 2 + c = a + c + 2 := by omega
  rw [e]
  exact h.symm

/-- **Pink's lemma.** If `A / lA` is finite and `K ≤ Aˣ`, there is `d` such that any `H ≤ K` with the same image as `K`
modulo `l ^ d` has the same image as `K` modulo `l ^ n` for every `n`. -/
theorem pink [Finite S] (hφ : ∀ X Y : A, φ X = φ Y ↔ ∃ Z, X = Y + (l : A) * Z) (K : Subgroup Aˣ) :
    ∃ d, ∀ H : Subgroup Aˣ, H ≤ K → (∀ k ∈ K, ∃ h ∈ H, ∃ Z : A, (k : A) = h + (l : A) ^ d * Z) →
      ∀ n, ∀ k ∈ K, ∃ h ∈ H, ∃ Z : A, (k : A) = h + (l : A) ^ n * Z := by
  obtain ⟨m0, hm0, hc⟩ := exists_grSet_const hφ K
  refine ⟨m0 + 1, fun H hHK hd => ?_⟩
  -- `H` has the same graded pieces as `K` from `m0` on
  have key : ∀ m, m0 ≤ m → grSet φ l K m ⊆ grSet φ l H m := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      rintro x ⟨X, k, hk, hkX, rfl⟩
      obtain ⟨h, hh, Z, hZ⟩ := hd k hk
      refine ⟨X - (l : A) * Z, h, hh, ?_, (hφ _ _).2 ⟨-Z, by rw [mul_neg, sub_eq_add_neg]⟩⟩
      rw [mul_sub, ← mul_assoc, ← pow_succ, ← add_sub_assoc, ← hkX, hZ, add_sub_cancel_right]
    | succ m hm ih =>
      rw [hc (m + 1) (hm.trans (Nat.le_succ m)), ← hc m hm]
      exact ih.trans (grSet_mono_succ hφ H (hm0.trans hm))
  intro n
  rcases le_total n (m0 + 1) with hn | hn
  · intro k hk
    obtain ⟨h, hh, Z, hZ⟩ := hd k hk
    refine ⟨h, hh, (l : A) ^ (m0 + 1 - n) * Z, ?_⟩
    rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hn, hZ]
  · induction n, hn using Nat.le_induction with
    | base => exact hd
    | succ n hn ih =>
      intro k hk
      obtain ⟨h, hh, Z, hZ⟩ := ih k hk
      have hmem : φ ((h⁻¹ : Aˣ) * Z) ∈ grSet φ l K n := by
        refine ⟨_, h⁻¹ * k, K.mul_mem (K.inv_mem (hHK hh)) hk, ?_, rfl⟩
        rw [Units.val_mul, hZ, mul_add, Units.inv_mul, ← mul_assoc, ← mul_assoc,
          ((Nat.cast_commute l ((h⁻¹ : Aˣ) : A)).pow_left n).eq]
      obtain ⟨Z', h', hh', hZ', hφ'⟩ := key n ((Nat.le_succ m0).trans hn) hmem
      obtain ⟨W, hW⟩ := (hφ _ _).1 hφ'.symm
      refine ⟨h * h', H.mul_mem hh hh', (h : A) * W, ?_⟩
      have hZ2 : Z = h * (Z' + (l : A) * W) := by rw [← hW, Units.mul_inv_cancel_left]
      have hcn : (h : A) * (l : A) ^ n = (l : A) ^ n * h := ((Nat.cast_commute l (h : A)).pow_left n).eq.symm
      have hcl : (h : A) * (l : A) = (l : A) * h := (Nat.cast_commute l (h : A)).eq.symm
      have e1 : (h : A) * (1 + (l : A) ^ n * Z') = h + (l : A) ^ n * (h * Z') := by
        rw [mul_add, mul_one, ← mul_assoc, hcn, mul_assoc]
      have e2 : (l : A) ^ (n + 1) * ((h : A) * W) = (l : A) ^ n * (h * ((l : A) * W)) := by
        rw [pow_succ, mul_assoc, ← mul_assoc (l : A), ← hcl, mul_assoc]
      rw [hZ, Units.val_mul, hZ', e1, e2, hZ2, mul_add (h : A), mul_add, add_assoc]

end Pink

end SFBAux

theorem solution
    (A : Type) [Ring A] (l : ℕ) [Finite (A ⧸ Ideal.span {(l : A)})] (K : Subgroup Aˣ) :
    ∃ d : ℕ, ∀ H : Subgroup Aˣ, H ≤ K →
      (∀ k ∈ K, ∃ h ∈ H, (k : A) - h ∈ Ideal.span {(l : A) ^ d}) →
        ∀ n : ℕ, ∀ k ∈ K, ∃ h ∈ H, (k : A) - h ∈ Ideal.span {(l : A) ^ n} := by
  have hmem : ∀ (n : ℕ) (X : A), X ∈ Ideal.span {(l : A) ^ n} ↔ ∃ Z, X = (l : A) ^ n * Z := fun n X => by
    rw [Ideal.mem_span_singleton']
    constructor
    · rintro ⟨a, rfl⟩; exact ⟨a, ((Nat.cast_commute l a).pow_left n).eq.symm⟩
    · rintro ⟨a, rfl⟩; exact ⟨a, ((Nat.cast_commute l a).pow_left n).eq.symm⟩
  have hsub : ∀ (n : ℕ) (X Y : A), X - Y ∈ Ideal.span {(l : A) ^ n} ↔ ∃ Z, X = Y + (l : A) ^ n * Z := fun n X Y => by
    rw [hmem]
    constructor
    · rintro ⟨Z, hZ⟩; exact ⟨Z, by rw [← hZ]; abel⟩
    · rintro ⟨Z, hZ⟩; exact ⟨Z, by rw [hZ]; abel⟩
  obtain ⟨d, hd⟩ := SFBAux.pink (A := A) (l := l) (S := A ⧸ Ideal.span {(l : A)})
    (φ := fun X => (Submodule.Quotient.mk X : A ⧸ Ideal.span {(l : A)})) (fun X Y => by
      have h := hsub 1 X Y
      rw [pow_one] at h
      exact (Submodule.Quotient.eq _).trans h) K
  refine ⟨d, fun H hHK h n k hk => ?_⟩
  obtain ⟨x, hx, hZ⟩ := hd H hHK (fun k hk => by
    obtain ⟨x, hx, hx'⟩ := h k hk
    exact ⟨x, hx, (hsub d _ _).1 hx'⟩) n k hk
  exact ⟨x, hx, (hsub n _ _).2 hZ⟩
