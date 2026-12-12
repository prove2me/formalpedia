-- Prove2me | solution 2 for HypercubeBirkhoffGapV3.balanced_walsh_parity_count
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T00:37:29.958565+00:00
-- url     : https://prove2.me/submissions/2910c034-d04c-42b2-a8e7-b24568babc5d

import Definitions.hex_45.hex_ce.Def_HypercubeBirkhoffGapV3_9XX9JZ
open HypercubeBirkhoffGapV3

theorem bit_shift (k L j : Nat) (hj : j < L) : ((k + 2 ^ L) / 2 ^ j) % 2 = (k / 2 ^ j) % 2 := by
  have h : (k + 2 ^ L) / 2 ^ j = k / 2 ^ j + 2 ^ (L - j) := by
    have : 2 ^ L = 2 ^ (L - j) * 2 ^ j := by rw [← Nat.pow_add]; congr 1; omega
    rw [this, Nat.add_mul_div_right _ _ (Nat.two_pow_pos j)]
  have h2 : 2 ∣ 2 ^ (L - j) := Nat.dvd_of_pow_dvd (by omega) (Nat.dvd_refl _)
  rw [h]; omega

theorem pc_shift (S L m : Nat) (hm : m ≤ L) : popcount (S + 2 ^ L) m = popcount S m := by
  induction m with
  | zero => simp [popcount]
  | succ n ih =>
    have := ih (by omega)
    have hb := bit_shift S L n (by omega)
    simp only [popcount]
    rw [this, hb]

theorem pc_top (S L : Nat) (hS : S < 2 ^ L) :
    popcount (S + 2 ^ L) (L + 1) = popcount S L + 1 ∧ popcount S (L + 1) = popcount S L := by
  have hq : (S + 2 ^ L) / 2 ^ L = 1 := by
    rw [Nat.add_div_right _ (Nat.two_pow_pos L), Nat.div_eq_of_lt hS]
  have hq0 : S / 2 ^ L = 0 := Nat.div_eq_of_lt hS
  constructor
  · simp only [popcount]
    rw [pc_shift S L L (Nat.le_refl _), hq]
    simp
  · simp only [popcount]
    rw [hq0]
    simp

theorem sumFin_add (f : Nat → Int) (n m : Nat) :
    sumFin f (n + m) = sumFin f n + sumFin (fun i => f (n + i)) m := by
  induction m with
  | zero => simp [sumFin]
  | succ k ih =>
    show sumFin f (n + k) + f (n + k) = _ + (sumFin (fun i => f (n + i)) k + f (n + k))
    rw [ih]; omega

theorem sumFin_congr (f g : Nat → Int) (n : Nat) (h : ∀ i, i < n → f i = g i) :
    sumFin f n = sumFin g n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    show sumFin f k + f k = sumFin g k + g k
    rw [ih (fun i hi => h i (by omega)), h k (by omega)]

theorem sumFin_even_odd (M : Nat) :
    sumFin (fun S => if popcount S (M + 1) % 2 = 0 then 1 else 0) (2 ^ (M + 1)) =
      sumFin (fun S => if popcount S M % 2 = 0 then 1 else 0) (2 ^ M) +
      sumFin (fun S => if popcount S M % 2 = 1 then 1 else 0) (2 ^ M) ∧
    sumFin (fun S => if popcount S (M + 1) % 2 = 1 then 1 else 0) (2 ^ (M + 1)) =
      sumFin (fun S => if popcount S M % 2 = 1 then 1 else 0) (2 ^ M) +
      sumFin (fun S => if popcount S M % 2 = 0 then 1 else 0) (2 ^ M) := by
  have e : 2 ^ (M + 1) = 2 ^ M + 2 ^ M := by rw [Nat.pow_succ]; omega
  rw [e, sumFin_add, sumFin_add]
  constructor
  · congr 1
    · apply sumFin_congr; intro i hi; rw [(pc_top i M hi).2]
    · apply sumFin_congr; intro i hi
      rw [Nat.add_comm, (pc_top i M hi).1]
      by_cases h : popcount i M % 2 = 0
      · have : (popcount i M + 1) % 2 = 1 := by omega
        simp [h, this]
      · have : (popcount i M + 1) % 2 = 0 := by omega
        simp [h, this]
  · congr 1
    · apply sumFin_congr; intro i hi; rw [(pc_top i M hi).2]
    · apply sumFin_congr; intro i hi
      rw [Nat.add_comm, (pc_top i M hi).1]
      by_cases h : popcount i M % 2 = 0
      · have : (popcount i M + 1) % 2 = 1 := by omega
        simp [h, this]
      · have : (popcount i M + 1) % 2 = 0 := by omega
        simp [h, this]

theorem solution (L : Nat) :
    sumFin (fun S => if popcount S (L + 1) % 2 = 0 then 1 else 0) (2 ^ (L + 1)) = (2 ^ L : Int) ∧
    sumFin (fun S => if popcount S (L + 1) % 2 = 1 then 1 else 0) (2 ^ (L + 1)) = (2 ^ L : Int) := by
  induction L with
  | zero =>
    decide
  | succ n ih =>
    obtain ⟨h1, h2⟩ := sumFin_even_odd (n + 1)
    rw [h1, h2, ih.1, ih.2]
    have : (2 : Int) ^ (n + 1) = 2 ^ n + 2 ^ n := by rw [Int.pow_succ]; omega
    omega
