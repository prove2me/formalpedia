-- Prove2me | solution 1 for IOM.alpha_values
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-27T15:29:40.062689+00:00
-- url     : https://prove2.me/submissions/82975a60-6c5f-4582-9db4-5a42e9ac465e

import Definitions.hex_98.hex_24.Def_IOM_GCM
import Theorems.hex_72.hex_e6.Thm_IOM_proposition_1
import Mathlib.Data.Set.Finite.List
set_option maxRecDepth 100000
namespace IOM.L2
open IOM

/-! ## int, str, blocks -/

theorem foldl_int (l : Bits) (acc : ℕ) :
    l.foldl (fun acc b => 2 * acc + b.toNat) acc = acc * 2 ^ l.length + int l := by
  induction l generalizing acc with
  | nil => simp [int]
  | cons b t ih =>
    have h1 : int (b :: t) = b.toNat * 2 ^ t.length + int t := by
      unfold int
      simp only [List.foldl_cons]
      rw [ih, ih]; simp
    rw [List.foldl_cons, ih, h1]; simp only [List.length_cons, pow_succ]
    have : 2 * acc * 2 ^ t.length = acc * (2 ^ t.length * 2) := by ring
    ring

theorem int_cons (b : Bool) (t : Bits) : int (b :: t) = b.toNat * 2 ^ t.length + int t := by
  unfold int
  simp only [List.foldl_cons]
  rw [foldl_int]; simp [int]

theorem int_lt (l : Bits) : int l < 2 ^ l.length := by
  induction l with
  | nil => simp [int]
  | cons b t ih =>
    rw [int_cons, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

theorem int_testBit (l : Bits) : ∀ i (hi : i < l.length),
    (int l).testBit (l.length - 1 - i) = l[i] := by
  induction l with
  | nil => intro i hi; simp at hi
  | cons b t ih =>
    intro i hi
    have hlt := int_lt t
    rw [int_cons, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ hlt]
    simp only [List.length_cons]
    cases i with
    | zero =>
      have : ¬ (t.length + 1 - 1 - 0 < t.length) := by omega
      rw [if_neg this]
      have : t.length + 1 - 1 - 0 - t.length = 0 := by omega
      rw [this]; cases b <;> simp
    | succ k =>
      have h1 : t.length + 1 - 1 - (k + 1) < t.length := by simp at hi; omega
      rw [if_pos h1]
      have := ih k (by simp at hi; omega)
      have e : t.length + 1 - 1 - (k + 1) = t.length - 1 - k := by omega
      have e' : t.length - (k + 1) = t.length - 1 - k := by omega
      simpa [e, e'] using this

theorem int_inj (a b : Bits) (hl : a.length = b.length) (h : int a = int b) : a = b := by
  apply List.ext_getElem hl
  intro i h1 h2
  have e1 := int_testBit a i h1
  have e2 := int_testBit b i h2
  rw [← e1, ← e2, h, hl]

theorem int_zeros (n : ℕ) : int (zeros n) = 0 := by
  induction n with
  | zero => simp [zeros, int]
  | succ n ih =>
    simp only [zeros, List.replicate_succ] at ih ⊢
    rw [int_cons, ih]; simp

theorem length_str (ℓ a : ℕ) : (str ℓ a).length = ℓ := by simp [str]

theorem getElem_str (ℓ a i : ℕ) (hi : i < (str ℓ a).length) :
    (str ℓ a)[i] = a.testBit (ℓ - 1 - i) := by
  simp [str]

theorem int_str (ℓ a : ℕ) : int (str ℓ a) = a % 2 ^ ℓ := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_mod_two_pow]
  by_cases hk : k < ℓ
  · have h1 : ℓ - 1 - k < (str ℓ a).length := by rw [length_str]; omega
    have := int_testBit (str ℓ a) (ℓ - 1 - k) h1
    rw [length_str, getElem_str] at this
    have e : ℓ - 1 - (ℓ - 1 - k) = k := by omega
    rw [e] at this
    rw [this]; simp [hk]
  · have := int_lt (str ℓ a)
    rw [length_str] at this
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le this (Nat.pow_le_pow_right (by norm_num) (by omega)))]
    simp [hk]

/-! ## inc -/

theorem str_int (y : Bits) (hy : y.length = 32) : str 32 (int y) = y := by
  apply int_inj _ _ (by rw [length_str, hy])
  rw [int_str]
  have := int_lt y
  rw [hy] at this
  exact Nat.mod_eq_of_lt this

theorem xorBits_self (A : Bits) : xorBits A A = zeros A.length := by
  unfold xorBits zeros
  induction A with
  | nil => simp
  | cons a t ih => simp only [List.zipWith_cons_cons, ih, List.length_cons, List.replicate_succ]; cases a <;> rfl


theorem alpha_zero : alpha 0 = 1 := by
  unfold alpha carrySetCard
  have : {D : Bits | ∃ Y : Bits, Y.length = 32 ∧ D = xorBits (str 32 ((int Y + 0) % 2 ^ 32)) Y} = {zeros 32} := by
    ext D
    simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨Y, hY, rfl⟩
      have h1 := int_lt Y
      rw [hY] at h1
      rw [Nat.add_zero, Nat.mod_eq_of_lt h1, str_int Y hY, xorBits_self, hY]
    · rintro rfl
      refine ⟨zeros 32, by simp [zeros], ?_⟩
      have h0 : int (zeros 32) = 0 := int_zeros 32
      rw [h0]
      have : str 32 ((0 + 0) % 2 ^ 32) = zeros 32 := by
        have := str_int (zeros 32) (by simp [zeros])
        rw [h0] at this; simpa using this
      rw [this, xorBits_self]; simp [zeros]
  rw [this]; simp

end IOM.L2

open IOM in
theorem solution :
    alpha 0 = 1 ∧ alpha 1 = 32 ∧ alpha 2 = 31 ∧ alpha 3 = 61 ∧ alpha 4 = 30 ∧ alpha 5 = 89 := by
  refine ⟨IOM.L2.alpha_zero, ?_, ?_, ?_, ?_, ?_⟩
  · have := proposition_1 1 1 32 (fun j => [0, 31].getD j 0) (fun j => [0, 1].getD j 0) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    show carrySetCard 32 1 = 32
    simpa [propOneAB] using this
  · have := proposition_1 2 1 32 (fun j => [1, 30].getD j 0) (fun j => [0, 1].getD j 0) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    show carrySetCard 32 2 = 31
    simpa [propOneAB] using this
  · have := proposition_1 3 1 32 (fun j => [0, 30].getD j 0) (fun j => [0, 2].getD j 0) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    show carrySetCard 32 3 = 61
    simpa [propOneAB] using this
  · have := proposition_1 4 1 32 (fun j => [2, 29].getD j 0) (fun j => [0, 1].getD j 0) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    show carrySetCard 32 4 = 30
    simpa [propOneAB] using this
  · have := proposition_1 5 2 32 (fun j => [0, 1, 29].getD j 0) (fun j => [0, 1, 1].getD j 0) (by omega) (by decide) (by decide) (by decide) (by decide) (by decide)
    show carrySetCard 32 5 = 89
    simpa [propOneAB] using this
