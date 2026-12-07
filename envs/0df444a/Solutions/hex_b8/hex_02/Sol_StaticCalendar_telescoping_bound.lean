-- Prove2me | solution 1 for StaticCalendar.telescoping_bound
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T16:34:39.435796+00:00
-- url     : https://prove2.me/submissions/69ad4eac-aebd-4ab6-b33c-78673d299965

import Mathlib
import Definitions.hex_1a.hex_46.Def_StaticCalendar_deltaAPX

open MeasureTheory

namespace StaticCalendarTB

noncomputable def p (n : ℕ) (a : ℝ) (k : ℕ) : ℝ :=
  ((n + 1).choose k : ℝ) * a ^ k * (1 - a) ^ (n + 1 - k)

noncomputable def q (n : ℕ) (a : ℝ) (k : ℕ) : ℝ :=
  (n.choose k : ℝ) * a ^ k * (1 - a) ^ (n - k)

lemma p_succ (n : ℕ) (a : ℝ) (k : ℕ) : p n a (k + 1) = a * q n a k + (1 - a) * q n a (k + 1) := by
  unfold p q
  rw [Nat.choose_succ_succ, Nat.add_sub_add_right]
  push_cast
  rcases lt_or_ge k n with h | h
  · obtain ⟨m, rfl⟩ : ∃ m, n = k + 1 + m := ⟨n - (k + 1), by omega⟩
    rw [show k + 1 + m - k = m + 1 by omega, show k + 1 + m - (k + 1) = m by omega]
    ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < k + 1)]
    ring

lemma p_zero (n : ℕ) (a : ℝ) : p n a 0 = (1 - a) * q n a 0 := by
  unfold p q; simp; ring

lemma p_mul (n : ℕ) (a : ℝ) (k : ℕ) : p n a (k + 1) * (k + 1) = (n + 1) * a * q n a k := by
  unfold p q
  have h := Nat.add_one_mul_choose_eq n k
  have h' : ((n + 1 : ℕ) : ℝ) * (n.choose k : ℝ) = ((n + 1).choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
    exact_mod_cast h
  rw [Nat.add_sub_add_right]
  push_cast at h' ⊢
  linear_combination a ^ (k + 1) * (1 - a) ^ (n - k) * h'.symm

lemma q_step (n : ℕ) (a : ℝ) (k : ℕ) (hk : k < n) :
    q n a (k + 1) * (k + 1) * (1 - a) = (n - k : ℝ) * a * q n a k := by
  unfold q
  have h := Nat.choose_succ_right_eq n k
  have h' : (n.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) = (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) := by
    exact_mod_cast h
  obtain ⟨m, rfl⟩ : ∃ m, n = k + 1 + m := ⟨n - (k + 1), by omega⟩
  rw [show k + 1 + m - k = m + 1 by omega, show k + 1 + m - (k + 1) = m by omega] at *
  push_cast at h' ⊢
  linear_combination a ^ (k + 1) * (1 - a) ^ (m + 1) * h'

lemma q_nonneg (n : ℕ) (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) (k : ℕ) : 0 ≤ q n a k := by
  unfold q
  have : 0 ≤ 1 - a := by linarith
  positivity

lemma telescope (n : ℕ) (a : ℝ) (j : ℕ) :
    ∑ k ∈ Finset.range (j + 1), p n a k * ((k : ℝ) - (n + 1) * a) =
      -((n + 1) * a * (1 - a) * q n a j) := by
  induction j with
  | zero => simp [p_zero]; ring
  | succ j ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 := p_succ n a j
    have h2 := p_mul n a j
    push_cast
    linear_combination h2 - (n + 1) * a * h1

lemma q_anti (n b : ℕ) (a : ℝ) (h0 : 0 ≤ a) (hab : (n + 1 : ℝ) * a = b) (hb : 1 ≤ b) :
    ∀ d, b - 1 + d ≤ n → q n a (b - 1 + d) ≤ q n a (b - 1) := by
  intro d
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro hd
    have hk : b - 1 + d < n := by omega
    refine le_trans ?_ (ih (by omega))
    have hst := q_step n a (b - 1 + d) hk
    set k := b - 1 + d with hkdef
    have hbk : (b : ℝ) ≤ k + 1 := by
      have : b ≤ k + 1 := by omega
      exact_mod_cast this
    have hbn : (b : ℝ) ≤ n := by
      have : b ≤ n := by omega
      exact_mod_cast this
    have ha1 : a < 1 := by
      by_contra h
      rw [not_lt] at h
      nlinarith
    have hnk : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := by
      rw [Nat.cast_sub hk.le]
    have hq := q_nonneg n a h0 ha1.le k
    have hq1 := q_nonneg n a h0 ha1.le (k + 1)
    rw [show k + 1 = b - 1 + (d + 1) by omega] at hst hq1
    have hpos : 0 < ((k : ℝ) + 1) * (1 - a) := by
      have : (0 : ℝ) ≤ k := by positivity
      apply mul_pos <;> linarith
    have key : ((n : ℝ) - k) * a ≤ ((k : ℝ) + 1) * (1 - a) := by nlinarith
    have : q n a (b - 1 + (d + 1)) * (((k : ℝ) + 1) * (1 - a)) ≤ q n a k * (((k : ℝ) + 1) * (1 - a)) := by
      calc q n a (b - 1 + (d + 1)) * (((k : ℝ) + 1) * (1 - a))
          = ((n : ℝ) - k) * a * q n a k := by linarith [hst]
        _ ≤ ((k : ℝ) + 1) * (1 - a) * q n a k := mul_le_mul_of_nonneg_right key hq
        _ = _ := by ring
    exact le_of_mul_le_mul_right this hpos

end StaticCalendarTB

open StaticCalendarTB in
theorem solution (T b : ℕ) (hb : 1 ≤ b) (hbT : b ≤ T) :
    1 + ((b : ℝ) / T) ^ T - (T.choose b : ℝ) * ((b : ℝ) / T) ^ b * (1 - (b : ℝ) / T) ^ (T - b) ≤
      StaticCalendar.deltaAPX T b := by
  obtain ⟨n, rfl⟩ : ∃ n, T = n + 1 := ⟨T - 1, by omega⟩
  set a : ℝ := (b : ℝ) / ((n + 1 : ℕ) : ℝ) with ha
  have hT : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hB : (0 : ℝ) < b := by exact_mod_cast hb
  have hab : (n + 1 : ℝ) * a = b := by
    rw [ha]; push_cast; field_simp
  have h0 : 0 ≤ a := by positivity
  have h1 : a ≤ 1 := by
    rw [ha, div_le_one hT]; exact_mod_cast hbT
  -- the expectation
  have hsum1 : ∑ k ∈ Finset.range (n + 1 + 1), p n a k = 1 := by
    have := (add_pow a (1 - a) (n + 1)).symm
    rw [show a + (1 - a) = 1 by ring, one_pow] at this
    rw [← this]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold p; ring
  have hE : StaticCalendar.binomMinExp (n + 1) a b = b - b * (1 - a) * q n a b := by
    unfold StaticCalendar.binomMinExp
    have hsplit : ∀ k ∈ Finset.range (n + 1 + 1),
        ((n + 1).choose k : ℝ) * a ^ k * (1 - a) ^ (n + 1 - k) * min (b : ℝ) k =
          (b : ℝ) * p n a k + p n a k * (min (b : ℝ) k - b) := by
      intro k _; unfold p; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, hsum1]
    have hsub : ∑ k ∈ Finset.range (n + 1 + 1), p n a k * (min (b : ℝ) k - b) =
        ∑ k ∈ Finset.range (b + 1), p n a k * ((k : ℝ) - (n + 1) * a) := by
      rw [← Finset.sum_subset (Finset.range_subset_range.mpr (by omega : b + 1 ≤ n + 1 + 1))]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have : k ≤ b := by simp at hk; omega
        have : (k : ℝ) ≤ b := by exact_mod_cast this
        rw [min_eq_right this, hab]
      · intro k _ hk
        have : b < k := by simp at hk; omega
        have : (b : ℝ) ≤ k := by exact_mod_cast this.le
        rw [min_eq_left this]; ring
    rw [hsub, telescope, hab]; ring
  unfold StaticCalendar.deltaAPX
  rw [hE]
  have hD : ((b : ℝ) - b * (1 - a) * q n a b) / b = 1 - (1 - a) * q n a b := by
    field_simp
  rw [hD]
  -- the bound a^n ≤ q_{b-1}
  have hmono := q_anti n b a h0 hab hb (n - (b - 1)) (by omega)
  rw [show b - 1 + (n - (b - 1)) = n by omega] at hmono
  have hqn : q n a n = a ^ n := by unfold q; simp
  rw [hqn] at hmono
  have hpb := p_succ n a (b - 1)
  rw [show b - 1 + 1 = b by omega] at hpb
  have hpb' : p n a b = ((n + 1 : ℕ).choose b : ℝ) * a ^ b * (1 - a) ^ (n + 1 - b) := by
    unfold p; ring
  rw [← hpb', hpb]
  have : a ^ (n + 1) ≤ a * q n a (b - 1) := by
    rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left hmono h0
  linarith
