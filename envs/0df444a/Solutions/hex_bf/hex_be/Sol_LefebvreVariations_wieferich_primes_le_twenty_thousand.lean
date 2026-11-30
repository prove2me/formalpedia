-- Prove2me | solution 1 for LefebvreVariations.wieferich_primes_le_twenty_thousand
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-28T14:07:35.632061+00:00
-- url     : https://prove2.me/submissions/40ce1570-bfc4-4f7a-9286-d1bda575a9ff

import Mathlib

/-- binary modular exponentiation with fuel -/
def pm (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % m
  | f + 1, b, e =>
      if e = 0 then 1 % m
      else if e % 2 = 1 then (b % m) * pm m f (b * b % m) (e / 2) % m
      else pm m f (b * b % m) (e / 2)

lemma pm_eq (m : ℕ) : ∀ (f b e : ℕ), e < 2 ^ f → pm m f b e = b ^ e % m := by
  intro f
  induction f with
  | zero => intro b e he; simp at he; subst he; simp [pm]
  | succ f ih =>
    intro b e he
    have he2 : e / 2 < 2 ^ f := by rw [pow_succ] at he; omega
    simp only [pm]
    split_ifs with h0 h1
    · subst h0; simp
    · rw [ih _ _ he2]
      conv_rhs => rw [← Nat.div_add_mod e 2, h1, pow_add, pow_mul, pow_one]
      conv_rhs => rw [show (b ^ 2) ^ (e / 2) * b = b * (b * b) ^ (e / 2) by ring, Nat.mul_mod,
        Nat.pow_mod, Nat.mul_mod b b]
      rw [← Nat.mul_mod b b]
    · have h2 : e % 2 = 0 := by omega
      rw [ih _ _ he2]
      conv_rhs => rw [← Nat.div_add_mod e 2, h2, add_zero, pow_mul]
      rw [sq, Nat.pow_mod (b * b)]

lemma check0 : (List.range' 0 5000).all
    (fun p => decide (p < 2) || p == 1093 || p == 3511 || pm (p * p) 15 2 (p - 1) != 1) = true := by
  decide +kernel

lemma check1 : (List.range' 5000 5000).all
    (fun p => decide (p < 2) || p == 1093 || p == 3511 || pm (p * p) 15 2 (p - 1) != 1) = true := by
  decide +kernel

lemma check2 : (List.range' 10000 5000).all
    (fun p => decide (p < 2) || p == 1093 || p == 3511 || pm (p * p) 15 2 (p - 1) != 1) = true := by
  decide +kernel

lemma check3 : (List.range' 15000 5001).all
    (fun p => decide (p < 2) || p == 1093 || p == 3511 || pm (p * p) 15 2 (p - 1) != 1) = true := by
  decide +kernel


lemma dvd_iff_mod (p : ℕ) (hp : 2 ≤ p) :
    ((p : ℤ) ^ 2 ∣ 2 ^ (p - 1) - 1) ↔ 2 ^ (p - 1) % (p * p) = 1 := by
  have h := Nat.modEq_iff_dvd (n := p * p) (a := 1) (b := 2 ^ (p - 1))
  push_cast at h
  rw [sq, ← h, Nat.ModEq, Nat.one_mod_eq_one.mpr (by nlinarith)]
  exact eq_comm

theorem solution :
    {p : ℕ | Nat.Prime p ∧ p ≤ 20000 ∧ ((p : ℤ)^2 ∣ 2^(p - 1) - 1)} = {1093, 3511} := by
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hp, hle, hd⟩
    have h2 := hp.two_le
    rw [dvd_iff_mod p h2, ← pm_eq (p * p) 15 2 (p - 1) (by norm_num; omega)] at hd
    by_contra hne
    push_neg at hne
    have hb : (decide (p < 2) || p == 1093 || p == 3511 || pm (p * p) 15 2 (p - 1) != 1) = true := by
      rcases (show p < 5000 ∨ (5000 ≤ p ∧ p < 10000) ∨ (10000 ≤ p ∧ p < 15000) ∨ 15000 ≤ p by omega)
        with h | h | h | h
      · exact List.all_eq_true.mp check0 p (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
      · exact List.all_eq_true.mp check1 p (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
      · exact List.all_eq_true.mp check2 p (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
      · exact List.all_eq_true.mp check3 p (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    simp [hd, hne.1, hne.2] at hb
    omega
  · rintro (rfl | rfl)
    · refine ⟨by norm_num, by norm_num, ?_⟩
      rw [dvd_iff_mod _ (by norm_num)]; decide +kernel
    · refine ⟨by norm_num, by norm_num, ?_⟩
      rw [dvd_iff_mod _ (by norm_num)]; decide +kernel
