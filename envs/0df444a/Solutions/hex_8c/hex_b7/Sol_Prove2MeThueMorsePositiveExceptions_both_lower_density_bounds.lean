-- Prove2me | solution 1 for Prove2MeThueMorsePositiveExceptions.both_lower_density_bounds
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T05:17:33.857938+00:00
-- url     : https://prove2.me/submissions/29a833c1-6abc-4128-b6b9-0554e2f803d5

import Definitions.hex_26.hex_77.Def_Prove2MeThueMorsePositiveExceptions

open Prove2MeThueMorsePositiveExceptions

open scoped BigOperators

theorem m204_t_even (k : ℕ) : thueSign (2*k) = thueSign k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rfl
  · unfold thueSign
    rw [Nat.digits_def' (by norm_num) (by omega)]
    simp [Nat.mul_mod_right]

theorem m204_t_odd (k : ℕ) : thueSign (2*k+1) = - thueSign k := by
  unfold thueSign
  rw [Nat.digits_def' (by norm_num) (by omega)]
  have h1 : (2*k+1) % 2 = 1 := by omega
  have h2 : (2*k+1) / 2 = k := by omega
  simp [h1, h2, pow_add]

theorem m204_c1 (n : ℕ) : coefficient 1 n = thueSign n := by
  simp only [coefficient]
  rw [Finset.sum_range_succ]
  rw [Finset.sum_eq_zero]
  · simp
  · intro j hj
    rw [Finset.mem_range] at hj
    have : n - j ≠ 0 := by omega
    simp [this]

abbrev C2 (n : ℕ) : ℤ := coefficient 2 n

theorem m204_c2 (n : ℕ) : C2 n = ∑ j ∈ Finset.range (n+1), thueSign j * thueSign (n-j) := by
  unfold C2 coefficient
  simp only [m204_c1]

theorem m204_split (f : ℕ → ℤ) (n : ℕ) :
    ∑ j ∈ Finset.range (2*n), f j = ∑ i ∈ Finset.range n, (f (2*i) + f (2*i+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

theorem m204_rec_odd (k : ℕ) : C2 (2*k+1) = -2 * C2 k := by
  rw [m204_c2, m204_c2, show 2*k+1+1 = 2*(k+1) by ring, m204_split, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  rw [show 2*k+1-2*i = 2*(k-i)+1 by omega, show 2*k+1-(2*i+1) = 2*(k-i) by omega,
    m204_t_even, m204_t_odd, m204_t_odd, m204_t_even]
  ring

theorem m204_rec_even (k : ℕ) : C2 (2*k+2) = C2 (k+1) + C2 k := by
  rw [m204_c2, m204_c2, m204_c2, show 2*k+2+1 = 2*(k+1)+1 by ring, Finset.sum_range_succ,
    m204_split, Finset.sum_add_distrib, Finset.sum_range_succ (fun j => thueSign j * thueSign (k+1-j))]
  have e1 : ∑ i ∈ Finset.range (k+1), thueSign (2*i) * thueSign (2*k+2-2*i)
      = ∑ i ∈ Finset.range (k+1), thueSign i * thueSign (k+1-i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [show 2*k+2-2*i = 2*(k+1-i) by omega, m204_t_even, m204_t_even]
  have e2 : ∑ i ∈ Finset.range (k+1), thueSign (2*i+1) * thueSign (2*k+2-(2*i+1))
      = ∑ i ∈ Finset.range (k+1), thueSign i * thueSign (k-i) := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [show 2*k+2-(2*i+1) = 2*(k-i)+1 by omega, m204_t_odd, m204_t_odd]
    ring
  have e3 : thueSign (2 * (k + 1)) * thueSign (2 * k + 2 - 2 * (k + 1))
      = thueSign (k + 1) * thueSign (k + 1 - (k + 1)) := by
    rw [show 2 * k + 2 - 2 * (k + 1) = 0 by omega, Nat.sub_self, m204_t_even]
  rw [e1, e2, e3]
  ring

theorem m204_stepE (Q n : ℕ) (x y : ℤ) (hQ : 1 ≤ Q) (hn : n = 2*Q)
    (h1 : C2 (Q-1) = x) (h2 : C2 Q = y) : C2 (n-1) = -2*x ∧ C2 n = x+y := by
  obtain ⟨p, rfl⟩ : ∃ p, Q = p+1 := ⟨Q-1, by omega⟩
  subst hn
  simp only [Nat.add_sub_cancel] at h1
  constructor
  · rw [show 2*(p+1)-1 = 2*p+1 by omega, m204_rec_odd, h1]
  · rw [show 2*(p+1) = 2*p+2 by omega, m204_rec_even, h1, h2]; ring

theorem m204_stepO (Q n : ℕ) (x y : ℤ) (hQ : 1 ≤ Q) (hn : n = 2*Q+1)
    (h1 : C2 (Q-1) = x) (h2 : C2 Q = y) : C2 (n-1) = x+y ∧ C2 n = -2*y := by
  obtain ⟨p, rfl⟩ : ∃ p, Q = p+1 := ⟨Q-1, by omega⟩
  subst hn
  simp only [Nat.add_sub_cancel] at h1
  constructor
  · rw [show 2*(p+1)+1-1 = 2*p+2 by omega, m204_rec_even, h1, h2]; ring
  · rw [m204_rec_odd, h2]
theorem m204_ex_0 (q : ℕ) (hq : 1 ≤ q) :
    C2 (512*q+0) = 171 * C2 (q-1) + 1 * C2 q := by
  have ha0 : C2 (q-1) = C2 (q-1) := rfl
  have hb0 : C2 q = C2 q := rfl
  obtain ⟨ha1, hb1⟩ := m204_stepE q (2*q+0) _ _ (by omega) (by omega) ha0 hb0
  obtain ⟨ha2, hb2⟩ := m204_stepE (2*q+0) (4*q+0) _ _ (by omega) (by omega) ha1 hb1
  obtain ⟨ha3, hb3⟩ := m204_stepE (4*q+0) (8*q+0) _ _ (by omega) (by omega) ha2 hb2
  obtain ⟨ha4, hb4⟩ := m204_stepE (8*q+0) (16*q+0) _ _ (by omega) (by omega) ha3 hb3
  obtain ⟨ha5, hb5⟩ := m204_stepE (16*q+0) (32*q+0) _ _ (by omega) (by omega) ha4 hb4
  obtain ⟨ha6, hb6⟩ := m204_stepE (32*q+0) (64*q+0) _ _ (by omega) (by omega) ha5 hb5
  obtain ⟨ha7, hb7⟩ := m204_stepE (64*q+0) (128*q+0) _ _ (by omega) (by omega) ha6 hb6
  obtain ⟨ha8, hb8⟩ := m204_stepE (128*q+0) (256*q+0) _ _ (by omega) (by omega) ha7 hb7
  obtain ⟨ha9, hb9⟩ := m204_stepE (256*q+0) (512*q+0) _ _ (by omega) (by omega) ha8 hb8
  rw [show 512*q+0 = (512*q+0) by omega, hb9]; ring

theorem m204_ex_1 (q : ℕ) (hq : 1 ≤ q) :
    C2 (512*q+1) = 170 * C2 (q-1) + -2 * C2 q := by
  have ha0 : C2 (q-1) = C2 (q-1) := rfl
  have hb0 : C2 q = C2 q := rfl
  obtain ⟨ha1, hb1⟩ := m204_stepE q (2*q+0) _ _ (by omega) (by omega) ha0 hb0
  obtain ⟨ha2, hb2⟩ := m204_stepE (2*q+0) (4*q+0) _ _ (by omega) (by omega) ha1 hb1
  obtain ⟨ha3, hb3⟩ := m204_stepE (4*q+0) (8*q+0) _ _ (by omega) (by omega) ha2 hb2
  obtain ⟨ha4, hb4⟩ := m204_stepE (8*q+0) (16*q+0) _ _ (by omega) (by omega) ha3 hb3
  obtain ⟨ha5, hb5⟩ := m204_stepE (16*q+0) (32*q+0) _ _ (by omega) (by omega) ha4 hb4
  obtain ⟨ha6, hb6⟩ := m204_stepE (32*q+0) (64*q+0) _ _ (by omega) (by omega) ha5 hb5
  obtain ⟨ha7, hb7⟩ := m204_stepE (64*q+0) (128*q+0) _ _ (by omega) (by omega) ha6 hb6
  obtain ⟨ha8, hb8⟩ := m204_stepE (128*q+0) (256*q+0) _ _ (by omega) (by omega) ha7 hb7
  obtain ⟨ha9, hb9⟩ := m204_stepO (256*q+0) (512*q+1) _ _ (by omega) (by omega) ha8 hb8
  rw [show 512*q+1 = (512*q+1) by omega, hb9]; ring

theorem m204_ex_2 (q : ℕ) (hq : 1 ≤ q) :
    C2 (512*q+2) = -171 * C2 (q-1) + -1 * C2 q := by
  have ha0 : C2 (q-1) = C2 (q-1) := rfl
  have hb0 : C2 q = C2 q := rfl
  obtain ⟨ha1, hb1⟩ := m204_stepE q (2*q+0) _ _ (by omega) (by omega) ha0 hb0
  obtain ⟨ha2, hb2⟩ := m204_stepE (2*q+0) (4*q+0) _ _ (by omega) (by omega) ha1 hb1
  obtain ⟨ha3, hb3⟩ := m204_stepE (4*q+0) (8*q+0) _ _ (by omega) (by omega) ha2 hb2
  obtain ⟨ha4, hb4⟩ := m204_stepE (8*q+0) (16*q+0) _ _ (by omega) (by omega) ha3 hb3
  obtain ⟨ha5, hb5⟩ := m204_stepE (16*q+0) (32*q+0) _ _ (by omega) (by omega) ha4 hb4
  obtain ⟨ha6, hb6⟩ := m204_stepE (32*q+0) (64*q+0) _ _ (by omega) (by omega) ha5 hb5
  obtain ⟨ha7, hb7⟩ := m204_stepE (64*q+0) (128*q+0) _ _ (by omega) (by omega) ha6 hb6
  obtain ⟨ha8, hb8⟩ := m204_stepO (128*q+0) (256*q+1) _ _ (by omega) (by omega) ha7 hb7
  obtain ⟨ha9, hb9⟩ := m204_stepE (256*q+1) (512*q+2) _ _ (by omega) (by omega) ha8 hb8
  rw [show 512*q+2 = (512*q+2) by omega, hb9]; ring

theorem m204_ex_16 (q : ℕ) (hq : 1 ≤ q) :
    C2 (512*q+16) = -45 * C2 (q-1) + -7 * C2 q := by
  have ha0 : C2 (q-1) = C2 (q-1) := rfl
  have hb0 : C2 q = C2 q := rfl
  obtain ⟨ha1, hb1⟩ := m204_stepE q (2*q+0) _ _ (by omega) (by omega) ha0 hb0
  obtain ⟨ha2, hb2⟩ := m204_stepE (2*q+0) (4*q+0) _ _ (by omega) (by omega) ha1 hb1
  obtain ⟨ha3, hb3⟩ := m204_stepE (4*q+0) (8*q+0) _ _ (by omega) (by omega) ha2 hb2
  obtain ⟨ha4, hb4⟩ := m204_stepE (8*q+0) (16*q+0) _ _ (by omega) (by omega) ha3 hb3
  obtain ⟨ha5, hb5⟩ := m204_stepO (16*q+0) (32*q+1) _ _ (by omega) (by omega) ha4 hb4
  obtain ⟨ha6, hb6⟩ := m204_stepE (32*q+1) (64*q+2) _ _ (by omega) (by omega) ha5 hb5
  obtain ⟨ha7, hb7⟩ := m204_stepE (64*q+2) (128*q+4) _ _ (by omega) (by omega) ha6 hb6
  obtain ⟨ha8, hb8⟩ := m204_stepE (128*q+4) (256*q+8) _ _ (by omega) (by omega) ha7 hb7
  obtain ⟨ha9, hb9⟩ := m204_stepE (256*q+8) (512*q+16) _ _ (by omega) (by omega) ha8 hb8
  rw [show 512*q+16 = (512*q+16) by omega, hb9]; ring

theorem m204_ex_30 (q : ℕ) (hq : 1 ≤ q) :
    C2 (512*q+30) = -39 * C2 (q-1) + 11 * C2 q := by
  have ha0 : C2 (q-1) = C2 (q-1) := rfl
  have hb0 : C2 q = C2 q := rfl
  obtain ⟨ha1, hb1⟩ := m204_stepE q (2*q+0) _ _ (by omega) (by omega) ha0 hb0
  obtain ⟨ha2, hb2⟩ := m204_stepE (2*q+0) (4*q+0) _ _ (by omega) (by omega) ha1 hb1
  obtain ⟨ha3, hb3⟩ := m204_stepE (4*q+0) (8*q+0) _ _ (by omega) (by omega) ha2 hb2
  obtain ⟨ha4, hb4⟩ := m204_stepE (8*q+0) (16*q+0) _ _ (by omega) (by omega) ha3 hb3
  obtain ⟨ha5, hb5⟩ := m204_stepO (16*q+0) (32*q+1) _ _ (by omega) (by omega) ha4 hb4
  obtain ⟨ha6, hb6⟩ := m204_stepO (32*q+1) (64*q+3) _ _ (by omega) (by omega) ha5 hb5
  obtain ⟨ha7, hb7⟩ := m204_stepO (64*q+3) (128*q+7) _ _ (by omega) (by omega) ha6 hb6
  obtain ⟨ha8, hb8⟩ := m204_stepO (128*q+7) (256*q+15) _ _ (by omega) (by omega) ha7 hb7
  obtain ⟨ha9, hb9⟩ := m204_stepE (256*q+15) (512*q+30) _ _ (by omega) (by omega) ha8 hb8
  rw [show 512*q+30 = (512*q+30) by omega, hb9]; ring

theorem m204_ex_158 (q : ℕ) (hq : 1 ≤ q) :
    C2 (512*q+158) = -15 * C2 (q-1) + -29 * C2 q := by
  have ha0 : C2 (q-1) = C2 (q-1) := rfl
  have hb0 : C2 q = C2 q := rfl
  obtain ⟨ha1, hb1⟩ := m204_stepE q (2*q+0) _ _ (by omega) (by omega) ha0 hb0
  obtain ⟨ha2, hb2⟩ := m204_stepO (2*q+0) (4*q+1) _ _ (by omega) (by omega) ha1 hb1
  obtain ⟨ha3, hb3⟩ := m204_stepE (4*q+1) (8*q+2) _ _ (by omega) (by omega) ha2 hb2
  obtain ⟨ha4, hb4⟩ := m204_stepE (8*q+2) (16*q+4) _ _ (by omega) (by omega) ha3 hb3
  obtain ⟨ha5, hb5⟩ := m204_stepO (16*q+4) (32*q+9) _ _ (by omega) (by omega) ha4 hb4
  obtain ⟨ha6, hb6⟩ := m204_stepO (32*q+9) (64*q+19) _ _ (by omega) (by omega) ha5 hb5
  obtain ⟨ha7, hb7⟩ := m204_stepO (64*q+19) (128*q+39) _ _ (by omega) (by omega) ha6 hb6
  obtain ⟨ha8, hb8⟩ := m204_stepO (128*q+39) (256*q+79) _ _ (by omega) (by omega) ha7 hb7
  obtain ⟨ha9, hb9⟩ := m204_stepE (256*q+79) (512*q+158) _ _ (by omega) (by omega) ha8 hb8
  rw [show 512*q+158 = (512*q+158) by omega, hb9]; ring

theorem m204_ex_166 (q : ℕ) (hq : 1 ≤ q) :
    C2 (512*q+166) = 17 * C2 (q-1) + 3 * C2 q := by
  have ha0 : C2 (q-1) = C2 (q-1) := rfl
  have hb0 : C2 q = C2 q := rfl
  obtain ⟨ha1, hb1⟩ := m204_stepE q (2*q+0) _ _ (by omega) (by omega) ha0 hb0
  obtain ⟨ha2, hb2⟩ := m204_stepO (2*q+0) (4*q+1) _ _ (by omega) (by omega) ha1 hb1
  obtain ⟨ha3, hb3⟩ := m204_stepE (4*q+1) (8*q+2) _ _ (by omega) (by omega) ha2 hb2
  obtain ⟨ha4, hb4⟩ := m204_stepO (8*q+2) (16*q+5) _ _ (by omega) (by omega) ha3 hb3
  obtain ⟨ha5, hb5⟩ := m204_stepE (16*q+5) (32*q+10) _ _ (by omega) (by omega) ha4 hb4
  obtain ⟨ha6, hb6⟩ := m204_stepE (32*q+10) (64*q+20) _ _ (by omega) (by omega) ha5 hb5
  obtain ⟨ha7, hb7⟩ := m204_stepO (64*q+20) (128*q+41) _ _ (by omega) (by omega) ha6 hb6
  obtain ⟨ha8, hb8⟩ := m204_stepO (128*q+41) (256*q+83) _ _ (by omega) (by omega) ha7 hb7
  obtain ⟨ha9, hb9⟩ := m204_stepE (256*q+83) (512*q+166) _ _ (by omega) (by omega) ha8 hb8
  rw [show 512*q+166 = (512*q+166) by omega, hb9]; ring

theorem m204_ex_272 (q : ℕ) (hq : 1 ≤ q) :
    C2 (512*q+272) = 19 * C2 (q-1) + 33 * C2 q := by
  have ha0 : C2 (q-1) = C2 (q-1) := rfl
  have hb0 : C2 q = C2 q := rfl
  obtain ⟨ha1, hb1⟩ := m204_stepO q (2*q+1) _ _ (by omega) (by omega) ha0 hb0
  obtain ⟨ha2, hb2⟩ := m204_stepE (2*q+1) (4*q+2) _ _ (by omega) (by omega) ha1 hb1
  obtain ⟨ha3, hb3⟩ := m204_stepE (4*q+2) (8*q+4) _ _ (by omega) (by omega) ha2 hb2
  obtain ⟨ha4, hb4⟩ := m204_stepE (8*q+4) (16*q+8) _ _ (by omega) (by omega) ha3 hb3
  obtain ⟨ha5, hb5⟩ := m204_stepO (16*q+8) (32*q+17) _ _ (by omega) (by omega) ha4 hb4
  obtain ⟨ha6, hb6⟩ := m204_stepE (32*q+17) (64*q+34) _ _ (by omega) (by omega) ha5 hb5
  obtain ⟨ha7, hb7⟩ := m204_stepE (64*q+34) (128*q+68) _ _ (by omega) (by omega) ha6 hb6
  obtain ⟨ha8, hb8⟩ := m204_stepE (128*q+68) (256*q+136) _ _ (by omega) (by omega) ha7 hb7
  obtain ⟨ha9, hb9⟩ := m204_stepE (256*q+136) (512*q+272) _ _ (by omega) (by omega) ha8 hb8
  rw [show 512*q+272 = (512*q+272) by omega, hb9]; ring

theorem m204_ex_324 (q : ℕ) (hq : 1 ≤ q) :
    C2 (512*q+324) = 7 * C2 (q-1) + -3 * C2 q := by
  have ha0 : C2 (q-1) = C2 (q-1) := rfl
  have hb0 : C2 q = C2 q := rfl
  obtain ⟨ha1, hb1⟩ := m204_stepO q (2*q+1) _ _ (by omega) (by omega) ha0 hb0
  obtain ⟨ha2, hb2⟩ := m204_stepE (2*q+1) (4*q+2) _ _ (by omega) (by omega) ha1 hb1
  obtain ⟨ha3, hb3⟩ := m204_stepO (4*q+2) (8*q+5) _ _ (by omega) (by omega) ha2 hb2
  obtain ⟨ha4, hb4⟩ := m204_stepE (8*q+5) (16*q+10) _ _ (by omega) (by omega) ha3 hb3
  obtain ⟨ha5, hb5⟩ := m204_stepE (16*q+10) (32*q+20) _ _ (by omega) (by omega) ha4 hb4
  obtain ⟨ha6, hb6⟩ := m204_stepE (32*q+20) (64*q+40) _ _ (by omega) (by omega) ha5 hb5
  obtain ⟨ha7, hb7⟩ := m204_stepO (64*q+40) (128*q+81) _ _ (by omega) (by omega) ha6 hb6
  obtain ⟨ha8, hb8⟩ := m204_stepE (128*q+81) (256*q+162) _ _ (by omega) (by omega) ha7 hb7
  obtain ⟨ha9, hb9⟩ := m204_stepE (256*q+162) (512*q+324) _ _ (by omega) (by omega) ha8 hb8
  rw [show 512*q+324 = (512*q+324) by omega, hb9]; ring

theorem m204_exist0 (q : ℕ) (hq : 1 ≤ q) :
    ∃ m, 512*q ≤ m ∧ m < 512*q+512 ∧ m % 3 = 0 ∧ C2 m ≤ 0 := by
  have e0 := m204_ex_0 q hq
  have e1 := m204_ex_1 q hq
  have e2 := m204_ex_2 q hq
  have e16 := m204_ex_16 q hq
  have e30 := m204_ex_30 q hq
  have e158 := m204_ex_158 q hq
  have e166 := m204_ex_166 q hq
  have e272 := m204_ex_272 q hq
  have e324 := m204_ex_324 q hq
  have hs : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
  rcases hs with hs | hs | hs
  · rcases le_or_gt (C2 (512*q+0)) 0 with h | h
    · exact ⟨_, by omega, by omega, by omega, h⟩
    rcases le_or_gt (C2 (512*q+30)) 0 with h' | h'
    · exact ⟨_, by omega, by omega, by omega, h'⟩
    rcases le_or_gt (C2 (512*q+324)) 0 with h'' | h''
    · exact ⟨_, by omega, by omega, by omega, h''⟩
    exfalso; linarith
  · rcases le_or_gt (C2 (512*q+1)) 0 with h | h
    · exact ⟨_, by omega, by omega, by omega, h⟩
    rcases le_or_gt (C2 (512*q+16)) 0 with h' | h'
    · exact ⟨_, by omega, by omega, by omega, h'⟩
    rcases le_or_gt (C2 (512*q+166)) 0 with h'' | h''
    · exact ⟨_, by omega, by omega, by omega, h''⟩
    exfalso; linarith
  · rcases le_or_gt (C2 (512*q+2)) 0 with h | h
    · exact ⟨_, by omega, by omega, by omega, h⟩
    rcases le_or_gt (C2 (512*q+158)) 0 with h' | h'
    · exact ⟨_, by omega, by omega, by omega, h'⟩
    rcases le_or_gt (C2 (512*q+272)) 0 with h'' | h''
    · exact ⟨_, by omega, by omega, by omega, h''⟩
    exfalso; linarith

theorem m204_exist1 (q : ℕ) (hq : 1 ≤ q) :
    ∃ m, 512*q ≤ m ∧ m < 512*q+512 ∧ m % 3 = 1 ∧ 0 ≤ C2 m := by
  have e0 := m204_ex_0 q hq
  have e1 := m204_ex_1 q hq
  have e2 := m204_ex_2 q hq
  have e16 := m204_ex_16 q hq
  have e30 := m204_ex_30 q hq
  have e158 := m204_ex_158 q hq
  have e166 := m204_ex_166 q hq
  have e272 := m204_ex_272 q hq
  have e324 := m204_ex_324 q hq
  have hs : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2 := by omega
  rcases hs with hs | hs | hs
  · rcases le_or_gt 0 (C2 (512*q+1)) with h | h
    · exact ⟨_, by omega, by omega, by omega, h⟩
    rcases le_or_gt 0 (C2 (512*q+16)) with h' | h'
    · exact ⟨_, by omega, by omega, by omega, h'⟩
    rcases le_or_gt 0 (C2 (512*q+166)) with h'' | h''
    · exact ⟨_, by omega, by omega, by omega, h''⟩
    exfalso; linarith
  · rcases le_or_gt 0 (C2 (512*q+2)) with h | h
    · exact ⟨_, by omega, by omega, by omega, h⟩
    rcases le_or_gt 0 (C2 (512*q+158)) with h' | h'
    · exact ⟨_, by omega, by omega, by omega, h'⟩
    rcases le_or_gt 0 (C2 (512*q+272)) with h'' | h''
    · exact ⟨_, by omega, by omega, by omega, h''⟩
    exfalso; linarith
  · rcases le_or_gt 0 (C2 (512*q+0)) with h | h
    · exact ⟨_, by omega, by omega, by omega, h⟩
    rcases le_or_gt 0 (C2 (512*q+30)) with h' | h'
    · exact ⟨_, by omega, by omega, by omega, h'⟩
    rcases le_or_gt 0 (C2 (512*q+324)) with h'' | h''
    · exact ⟨_, by omega, by omega, by omega, h''⟩
    exfalso; linarith

theorem m204_exist (j : ℕ) (hj : j = 0 ∨ j = 1) (q : ℕ) :
    ∃ n, 1 ≤ q → (512*q ≤ 3*n+j ∧ 3*n+j < 512*q+512 ∧ signInt (C2 (3*n+j)) ≠ (-1:ℤ)^j) := by
  by_cases hq : 1 ≤ q
  · rcases hj with rfl | rfl
    · obtain ⟨m, h1, h2, h3, h4⟩ := m204_exist0 q hq
      refine ⟨m/3, fun _ => ?_⟩
      have hm : 3*(m/3)+0 = m := by omega
      rw [hm]
      refine ⟨h1, h2, ?_⟩
      unfold signInt
      split_ifs <;> simp <;> omega
    · obtain ⟨m, h1, h2, h3, h4⟩ := m204_exist1 q hq
      refine ⟨m/3, fun _ => ?_⟩
      have hm : 3*(m/3)+1 = m := by omega
      rw [hm]
      refine ⟨h1, h2, ?_⟩
      unfold signInt
      split_ifs <;> simp <;> omega
  · exact ⟨0, fun h => absurd h hq⟩

theorem m204_card (j : ℕ) (hj : j = 0 ∨ j = 1) (N : ℕ) (hN : 1024 ≤ N)
    [DecidablePred (fun n : ℕ => signInt (C2 (3*n+j)) ≠ (-1:ℤ)^j)] :
    N ≤ 256 * ((Finset.range N).filter (fun n => signInt (C2 (3*n+j)) ≠ (-1:ℤ)^j)).card := by
  choose f hf using m204_exist j hj
  have key : (Finset.Ico 1 (3*N/512)).card ≤
      ((Finset.range N).filter (fun n => signInt (C2 (3*n+j)) ≠ (-1:ℤ)^j)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro q hq
      simp only [Finset.coe_Ico, Set.mem_Ico] at hq
      obtain ⟨h1, h2, h3⟩ := hf q hq.1
      simp only [Finset.coe_filter, Finset.mem_range]
      refine ⟨?_, h3⟩
      omega
    · intro a ha b hb hab
      simp only [Finset.coe_Ico, Set.mem_Ico] at ha hb
      obtain ⟨a1, a2, _⟩ := hf a ha.1
      obtain ⟨b1, b2, _⟩ := hf b hb.1
      rw [hab] at a1 a2
      omega
  rw [Nat.card_Ico] at key
  omega

theorem m204_gen (j : ℕ) (hj : j = 0 ∨ j = 1) : (1/256 : ℝ) ≤ exceptionLowerDensity j := by
  unfold exceptionLowerDensity
  apply Filter.le_liminf_of_le
  · apply Filter.isCoboundedUnder_ge_of_le Filter.atTop (x := 1)
    intro N
    unfold exceptionProportion
    apply div_le_one_of_le₀ _ (by positivity)
    exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_range N).le
  · rw [Filter.eventually_atTop]
    refine ⟨1024, fun N hN => ?_⟩
    unfold exceptionProportion
    have hN' : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    rw [le_div_iff₀ hN']
    have := m204_card j hj N hN
    have h2 : (N:ℝ) ≤ 256 * (({n ∈ Finset.range N | signInt (C2 (3 * n + j)) ≠ (-1:ℤ) ^ j}.card : ℕ) : ℝ) := by
      exact_mod_cast this
    convert (show (1/256:ℝ) * N ≤ (({n ∈ Finset.range N | signInt (C2 (3 * n + j)) ≠ (-1:ℤ) ^ j}.card : ℕ) : ℝ) by linarith)

theorem solution :
    (1/512 : ℝ) ≤ exceptionLowerDensity 0 ∧
    (1/256 : ℝ) ≤ exceptionLowerDensity 1 := by
  refine ⟨le_trans (by norm_num) (m204_gen 0 (Or.inl rfl)), m204_gen 1 (Or.inr rfl)⟩
