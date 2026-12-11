-- Prove2me | solution 1 for ParityEntropyCodeV3.walsh_orthogonality
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T14:06:43.386897+00:00
-- url     : https://prove2.me/submissions/541dd668-0993-422f-a115-9c8c51283c3f

import Mathlib
import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3

theorem pe_spin_add (k j y : Nat) (h : j < k) : spinBit (2 ^ k + y) j = spinBit y j := by
  unfold spinBit
  have h1 : (2 ^ k + y).testBit j = y.testBit j := Nat.testBit_two_pow_add_gt h y
  have e : ∀ z : Nat, ((z >>> j) % 2 == 0) = !(z.testBit j) := by
    intro z
    rw [Nat.testBit, Nat.one_and_eq_mod_two]
    rcases Nat.mod_two_eq_zero_or_one (z >>> j) with h | h <;> simp [h]
  rw [e, e, h1]

theorem pe_walsh_add (n : Nat) : ∀ (S k y : Nat), n ≤ k → walsh n S (2 ^ k + y) = walsh n S y := by
  induction n with
  | zero => intro S k y _; simp [walsh]
  | succ n ih =>
    intro S k y hk
    simp only [walsh]
    rw [ih S k y (by omega), pe_spin_add k n y (by omega)]

theorem pe_walsh_mod (n : Nat) : ∀ (S x : Nat), walsh n (S % 2 ^ n) x = walsh n S x := by
  induction n with
  | zero => intro S x; simp [walsh]
  | succ n ih =>
    intro S x
    have hb : ((S % 2 ^ (n+1)) >>> n) % 2 = (S >>> n) % 2 := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_succ]
      rw [Nat.mod_mul_right_div_self, Nat.mod_mod]
    have hm : S % 2 ^ (n+1) % 2 ^ n = S % 2 ^ n := by
      rw [Nat.pow_succ]; exact Nat.mod_mul_right_mod S (2^n) 2
    simp only [walsh]
    rw [hb]
    have := ih (S % 2 ^ (n+1)) x
    rw [hm] at this
    simp only [← this, ih S x]

theorem pe_spin_low (n y : Nat) (h : y < 2 ^ n) : spinBit y n = 1 := by
  unfold spinBit
  rw [Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt h]; simp

theorem pe_spin_high (n y : Nat) (h : y < 2 ^ n) : spinBit (2 ^ n + y) n = -1 := by
  unfold spinBit
  rw [Nat.shiftRight_eq_div_pow]
  have : (2 ^ n + y) / 2 ^ n = 1 := by
    rw [Nat.add_comm, Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt h]
  rw [this]; simp

theorem pe_sum_split (m : Nat) (f : Nat → Int) :
    sumRange (2 * m) f = sumRange m f + sumRange m (fun y => f (m + y)) := by
  have : ∀ j, sumRange (m + j) f = sumRange m f + sumRange j (fun y => f (m + y)) := by
    intro j
    induction j with
    | zero => simp [sumRange]
    | succ j ih => rw [show m + (j+1) = (m+j)+1 from rfl, sumRange, sumRange, ih]; ring
  rw [two_mul]; exact this m

theorem pe_sumRange_congr (m : Nat) (f g : Nat → Int) (h : ∀ x, x < m → f x = g x) :
    sumRange m f = sumRange m g := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [sumRange]; rw [ih (fun x hx => h x (by omega)), h m (by omega)]

theorem pe_sumRange_const (m : Nat) (c : Int) : sumRange m (fun _ => c) = m * c := by
  induction m with
  | zero => simp [sumRange]
  | succ m ih => simp only [sumRange, ih]; push_cast; ring

theorem pe_sumRange_neg (m : Nat) (f : Nat → Int) : sumRange m (fun x => - f x) = - sumRange m f := by
  induction m with
  | zero => simp [sumRange]
  | succ m ih => simp only [sumRange, ih]; ring

theorem pe_orth (n : Nat) : ∀ S T : Nat,
    sumRange (2 ^ n) (fun x => walsh n S x * walsh n T x) =
      if S % 2 ^ n == T % 2 ^ n then ((2 ^ n : Nat) : Int) else 0 := by
  induction n with
  | zero => intro S T; simp [sumRange, walsh, Nat.mod_one]
  | succ n ih =>
    intro S T
    have hp : 2 ^ (n+1) = 2 * 2 ^ n := by rw [Nat.pow_succ]; ring
    rw [hp, pe_sum_split]
    -- bits
    have hSd : S % 2 ^ (n+1) = (S >>> n) % 2 * 2 ^ n + S % 2 ^ n := by
      rw [Nat.shiftRight_eq_div_pow, Nat.pow_succ, Nat.mod_mul]; ring
    have hTd : T % 2 ^ (n+1) = (T >>> n) % 2 * 2 ^ n + T % 2 ^ n := by
      rw [Nat.shiftRight_eq_div_pow, Nat.pow_succ, Nat.mod_mul]; ring
    have hSl : S % 2 ^ n < 2 ^ n := Nat.mod_lt _ (by positivity)
    have hTl : T % 2 ^ n < 2 ^ n := Nat.mod_lt _ (by positivity)
    have hs2 := Nat.mod_two_eq_zero_or_one (S >>> n)
    have ht2 := Nat.mod_two_eq_zero_or_one (T >>> n)
    have hhigh : ∀ y, y < 2 ^ n →
        walsh (n+1) S (2 ^ n + y) * walsh (n+1) T (2 ^ n + y) =
        (if (S >>> n) % 2 == 1 then (-1 : Int) else 1) * (if (T >>> n) % 2 == 1 then (-1 : Int) else 1) *
          (walsh n S y * walsh n T y) := by
      intro y hy
      simp only [walsh, pe_spin_high n y hy, pe_walsh_add n S n y le_rfl, pe_walsh_add n T n y le_rfl]
      split_ifs <;> simp
    have hlow' : ∀ x, x < 2 ^ n → (walsh (n+1) S x * walsh (n+1) T x) =
        (if (S >>> n) % 2 == 1 then (1:Int) else 1) * (if (T >>> n) % 2 == 1 then (1 : Int) else 1) *
          (walsh n S x * walsh n T x) := by
      intro x hx
      simp only [walsh, pe_spin_low n x hx]
      split_ifs <;> simp
    rw [pe_sumRange_congr _ _ (fun x => (if (S >>> n) % 2 == 1 then (1:Int) else 1) * (if (T >>> n) % 2 == 1 then (1 : Int) else 1) *
          (walsh n S x * walsh n T x)) hlow',
        pe_sumRange_congr _ _ (fun y => (if (S >>> n) % 2 == 1 then (-1 : Int) else 1) * (if (T >>> n) % 2 == 1 then (-1 : Int) else 1) *
          (walsh n S y * walsh n T y)) (fun y hy => hhigh y hy)]
    have key : ∀ (a b : Int), sumRange (2 ^ n) (fun x => a * b * (walsh n S x * walsh n T x)) = a * b * sumRange (2 ^ n) (fun x => walsh n S x * walsh n T x) := by
      intro a b
      generalize 2 ^ n = m
      induction m with
      | zero => simp [sumRange]
      | succ m ih => simp only [sumRange, ih]; ring
    rw [key, key, ih S T]
    rw [hp] at hSd hTd
    simp only [hSd, hTd]
    rcases hs2 with h1 | h1 <;> rcases ht2 with h2 | h2 <;>
    simp [h1, h2, hp] <;> first | omega | skip

theorem solution (n S T : Nat) (hS : S < 2 ^ n) (hT : T < 2 ^ n) :
    sumRange (2 ^ n) (fun x => walsh n S x * walsh n T x) =
      if S == T then ((2 ^ n : Nat) : Int) else 0 := by
  rw [pe_orth, Nat.mod_eq_of_lt hS, Nat.mod_eq_of_lt hT]
