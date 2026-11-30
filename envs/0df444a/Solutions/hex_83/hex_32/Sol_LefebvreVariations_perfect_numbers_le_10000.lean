-- Prove2me | solution 1 for LefebvreVariations.perfect_numbers_le_10000
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-28T17:13:28.25713+00:00
-- url     : https://prove2.me/submissions/3c4d6f4a-f798-4347-af32-79a296a752c7

import Mathlib

/-- Contribution of a candidate divisor `d ≤ √n`: `d + n/d`, or `d` if `d*d = n`. -/
def pTerm (n d : ℕ) : ℕ :=
  bif (n % d).beq 0 then (bif (d * d).blt n then d + n / d else bif (d * d).beq n then d else 0) else 0

/-- `∑ j < J, pTerm m (2j+1)`. -/
def oddSig (m J : ℕ) : ℕ := Nat.rec 0 (fun j acc => acc + pTerm m (2 * j + 1)) J

def allBelow (P : ℕ → Bool) (f : ℕ) : Bool := Nat.rec true (fun i acc => acc && P i) f

def isPerf (n : ℕ) : Bool := n.beq 0 || n.beq 6 || n.beq 28 || n.beq 496 || n.beq 8128

def chkK (m s k : ℕ) : Bool :=
  !(2 ^ k * m).ble 10000 || (((2 ^ (k + 1) - 1) * s).beq (2 * (2 ^ k * m)) == isPerf (2 ^ k * m))

def chkM (m s : ℕ) : Bool := allBelow (chkK m s) 14

def chkI (i : ℕ) : Bool := chkM (2 * i + 1) (oddSig (2 * i + 1) 51)

set_option maxRecDepth 100000 in
theorem chk_ok : allBelow chkI 5000 = true := by decide +kernel

theorem allBelow_iff (P : ℕ → Bool) (f : ℕ) : allBelow P f = true ↔ ∀ i < f, P i = true := by
  induction f with
  | zero => simp [allBelow]
  | succ f ih =>
    change (allBelow P f && P f) = true ↔ _
    rw [Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
      · exact h1 i h
      · subst h; exact h2
    · intro h; exact ⟨fun i hi => h i (by omega), h f (by omega)⟩

theorem beq_dec (a b : ℕ) : a.beq b = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp
  · rw [decide_eq_false h, Bool.eq_false_iff]; intro h'; exact h (Nat.eq_of_beq_eq_true h')

theorem blt_dec (a b : ℕ) : a.blt b = decide (a < b) := by
  by_cases h : a < b
  · simp [h, Nat.blt_eq]
  · rw [decide_eq_false h, Bool.eq_false_iff]; intro h'; exact h (Nat.le_of_ble_eq_true h')

theorem ble_dec (a b : ℕ) : a.ble b = decide (a ≤ b) := by
  by_cases h : a ≤ b
  · simp [h, Nat.ble_eq]
  · rw [decide_eq_false h, Bool.eq_false_iff]; intro h'; exact h (Nat.le_of_ble_eq_true h')

theorem pTerm_eq (n d : ℕ) : pTerm n d =
    if n % d = 0 then (if d * d < n then d + n / d else if d * d = n then d else 0) else 0 := by
  simp only [pTerm, beq_dec, blt_dec, Bool.cond_decide]

theorem pTerm_zero {n : ℕ} (hn : n ≠ 0) : pTerm n 0 = 0 := by
  rw [pTerm_eq]; simp [hn]

/-- Divisor-pairing identity. -/
theorem sum_range_pTerm {n B : ℕ} (hn : n ≠ 0) (hB : n < B * B) :
    ∑ d ∈ Finset.range B, pTerm n d = ∑ d ∈ n.divisors, d := by
  set g : ℕ → ℕ := fun d => if d * d < n then d + n / d else if d * d = n then d else 0
  have key : ∑ d ∈ n.divisors, d = ∑ d ∈ n.divisors, g d := by
    have h1 : ∀ d ∈ n.divisors, d = (if d * d < n then d else 0) + (if d * d = n then d else 0)
        + (if n < d * d then d else 0) := by
      intro d _
      rcases lt_trichotomy (d * d) n with h | h | h
      · simp [h, h.ne, not_lt.2 h.le]
      · simp [h]
      · simp [h, h.ne', not_lt.2 h.le]
    have h2 : ∑ d ∈ n.divisors, (if n < d * d then d else 0)
        = ∑ d ∈ n.divisors, (if d * d < n then n / d else 0) := by
      rw [← Nat.sum_div_divisors n (fun d => if n < d * d then d else 0)]
      apply Finset.sum_congr rfl
      intro d hd
      obtain ⟨hdn, -⟩ := Nat.mem_divisors.1 hd
      obtain ⟨e, rfl⟩ := hdn
      have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
      have he0 : 0 < e := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
      rw [Nat.mul_div_cancel_left e hd0]
      have : d * e < e * e ↔ d * d < d * e := by
        rw [Nat.mul_lt_mul_right he0, Nat.mul_lt_mul_left hd0]
      simp only [this]
    calc ∑ d ∈ n.divisors, d
        = ∑ d ∈ n.divisors, ((if d * d < n then d else 0) + (if d * d = n then d else 0)
          + (if n < d * d then d else 0)) := Finset.sum_congr rfl h1
      _ = ∑ d ∈ n.divisors, ((if d * d < n then d else 0) + (if d * d = n then d else 0))
          + ∑ d ∈ n.divisors, (if d * d < n then n / d else 0) := by
            rw [Finset.sum_add_distrib, h2]
      _ = ∑ d ∈ n.divisors, g d := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro d _
            simp only [g]
            rcases lt_trichotomy (d * d) n with h | h | h
            · simp [h, h.ne]
            · simp [h]
            · simp [h.ne', not_lt.2 h.le]
  rw [key]
  have hsub : ∀ d ∈ Finset.range B, pTerm n d = if d ∈ n.divisors then g d else 0 := by
    intro d _
    rw [pTerm_eq]
    by_cases hd : d = 0
    · subst hd; simp [hn]
    · simp only [Nat.mem_divisors, ← Nat.dvd_iff_mod_eq_zero, hn, ne_eq, not_false_eq_true,
        and_true, g]
  rw [Finset.sum_congr rfl hsub, ← Finset.sum_filter]
  apply Finset.sum_subset
  · intro d hd
    exact (Finset.mem_filter.1 hd).2
  · intro d hd hnot
    have hdB : B ≤ d := by
      by_contra h
      exact hnot (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hd⟩)
    have : B * B ≤ d * d := Nat.mul_le_mul hdB hdB
    simp only [g]
    rw [if_neg (by omega), if_neg (by omega)]

theorem oddSig_eq (m J : ℕ) : oddSig m J = ∑ j ∈ Finset.range J, pTerm m (2 * j + 1) := by
  induction J with
  | zero => rfl
  | succ J ih => rw [Finset.sum_range_succ, ← ih]; rfl

theorem sum_range_two_mul {m : ℕ} (hm : Odd m) (J : ℕ) :
    ∑ d ∈ Finset.range (2 * J), pTerm m d = oddSig m J := by
  rw [oddSig_eq]
  induction J with
  | zero => simp
  | succ J ih =>
    rw [show 2 * (J + 1) = 2 * J + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    have h0 : pTerm m (2 * J) = 0 := by
      rw [pTerm_eq, if_neg]
      intro h
      have hd : 2 * J ∣ m := Nat.dvd_of_mod_eq_zero h
      rcases Nat.eq_zero_or_pos J with hJ | hJ
      · subst hJ; simp at hd; subst hd; simp at hm
      · exact (Nat.not_even_iff_odd.2 hm) (even_iff_two_dvd.2 (dvd_trans (Dvd.intro J rfl) hd))
    rw [h0, Nat.add_zero]

theorem sigma_odd {m : ℕ} (hm : Odd m) (hle : m ≤ 10000) :
    ∑ d ∈ m.divisors, d = oddSig m 51 := by
  rw [← sum_range_pTerm (B := 2 * 51) (by rintro rfl; simp at hm) (by omega),
    sum_range_two_mul hm]

theorem sigma_two_pow (k : ℕ) : ∑ d ∈ (2 ^ k).divisors, d = 2 ^ (k + 1) - 1 := by
  rw [← ArithmeticFunction.sigma_one_apply, ArithmeticFunction.sigma_one_apply_prime_pow Nat.prime_two,
    Nat.geomSum_eq le_rfl]
  simp

theorem isPerf_iff (n : ℕ) : isPerf n = true ↔ n = 0 ∨ n = 6 ∨ n = 28 ∨ n = 496 ∨ n = 8128 := by
  simp [isPerf, beq_dec, or_assoc]

theorem key {n : ℕ} (hn : 0 < n) (hle : n ≤ 10000) :
    (∑ d ∈ n.divisors, d = 2 * n ↔ isPerf n = true) := by
  obtain ⟨k, m, hm, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hn.ne'
  have hm0 : 0 < m := hm.pos
  have hk : k < 14 := by
    have h1 : 2 ^ k ≤ 2 ^ k * m := Nat.le_mul_of_pos_right _ hm0
    by_contra h
    have : 2 ^ 14 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hmle : m ≤ 10000 := le_trans (Nat.le_mul_of_pos_left _ (by positivity)) hle
  obtain ⟨i, rfl⟩ := hm
  have hi : i < 5000 := by omega
  have h := (allBelow_iff _ _).1 chk_ok i hi
  simp only [chkI, chkM] at h
  have h2 := (allBelow_iff _ _).1 h k hk
  simp only [chkK, ble_dec, beq_dec, hle, decide_true, Bool.not_true, Bool.false_or,
    beq_iff_eq] at h2
  rw [Nat.Coprime.sum_divisors_mul (Nat.Coprime.pow_left k (Nat.coprime_two_left.2 ⟨i, rfl⟩)),
    sigma_two_pow, sigma_odd ⟨i, rfl⟩ hmle, ← h2]
  simp

theorem solution :
    {n : ℕ | n ≤ 10000 ∧ n.divisors.sum id = 2 * n} =
    (({0, 6, 28, 496, 8128} : Finset ℕ) : Set ℕ) := by
  ext n
  simp only [Set.mem_ofPred_eq, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff, ← isPerf_iff]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [isPerf]
  · show (n ≤ 10000 ∧ ∑ d ∈ n.divisors, d = 2 * n) ↔ _
    constructor
    · rintro ⟨hle, h⟩; exact (key hn hle).1 h
    · intro h
      have hle : n ≤ 10000 := by
        rw [isPerf_iff] at h; omega
      exact ⟨hle, (key hn hle).2 h⟩
