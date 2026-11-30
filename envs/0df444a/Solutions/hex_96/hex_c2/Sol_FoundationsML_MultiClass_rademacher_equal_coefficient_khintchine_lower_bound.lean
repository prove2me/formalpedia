-- Prove2me | solution 1 for FoundationsML.MultiClass.rademacher_equal_coefficient_khintchine_lower_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:32:40.230074+00:00
-- url     : https://prove2.me/submissions/8f1ee3f0-0d49-4ab9-954a-21575f8e227b

import Mathlib

open Finset

namespace KHLAux

/-- integer Rademacher sum -/
def Sz {m : ℕ} (ε : Fin m → Bool) : ℤ := ∑ k, if ε k then 1 else -1

lemma Sz_cons {m : ℕ} (b : Bool) (ε : Fin m → Bool) :
    Sz (Fin.cons b ε : Fin (m + 1) → Bool) = (if b then 1 else -1) + Sz ε := by
  simp [Sz, Fin.sum_univ_succ]

lemma abs_add_abs (x : ℤ) : |x + 1| + |x - 1| = 2 * |x| + 2 * (if x = 0 then 1 else 0) := by
  rcases lt_trichotomy x 0 with h | h | h
  · rw [abs_of_nonpos (by omega), abs_of_neg (by omega), abs_of_neg h, if_neg (by omega)]; ring
  · subst h; simp
  · rw [abs_of_pos (by omega), abs_of_nonneg (by omega), abs_of_pos h, if_neg (by omega)]; ring

def T (m : ℕ) : ℤ := ∑ ε : Fin m → Bool, |Sz ε|
def Z (m : ℕ) : ℤ := ∑ ε : Fin m → Bool, if Sz ε = 0 then 1 else 0

lemma T_succ (m : ℕ) : T (m + 1) = 2 * T m + 2 * Z m := by
  unfold T Z
  rw [← (Fin.consEquiv (fun _ : Fin (m + 1) => Bool)).sum_comp]
  have hc : ∀ (b : Bool) (ε : Fin m → Bool),
      (Fin.consEquiv (fun _ : Fin (m + 1) => Bool)) (b, ε) = Fin.cons b ε := fun _ _ => rfl
  simp only [hc, Fintype.sum_prod_type, Fintype.sum_bool, Sz_cons, if_true,
    Bool.false_eq_true, if_false]
  rw [← sum_add_distrib, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun ε _ => ?_
  have := abs_add_abs (Sz ε)
  rw [show (1 : ℤ) + Sz ε = Sz ε + 1 by ring, show (-1 : ℤ) + Sz ε = Sz ε - 1 by ring, this]

lemma Z_nonneg (m : ℕ) : 0 ≤ Z m := sum_nonneg fun ε _ => by split_ifs <;> norm_num

lemma Z_even (k : ℕ) : (Nat.centralBinom k : ℤ) ≤ Z (2 * k) := by
  unfold Z
  rw [sum_boole]
  norm_cast
  rw [Nat.centralBinom_eq_two_mul_choose, ← card_fin (2 * k), ← card_powersetCard k (univ : Finset (Fin (2 * k))),
    card_fin]
  refine card_le_card_of_injOn (fun s i => decide (i ∈ s)) ?_ ?_
  · intro s hs
    rw [mem_coe, mem_powersetCard] at hs
    rw [mem_coe, mem_filter]
    refine ⟨mem_univ _, ?_⟩
    simp only [Sz, decide_eq_true_eq]
    rw [sum_ite, sum_const, sum_const, filter_mem_eq_inter, univ_inter, hs.2]
    have hc : (filter (fun x => x ∉ s) univ).card = 2 * k - k := by
      have e : (filter (fun x => x ∉ s) univ) = univ \ s := by ext; simp
      rw [e, card_sdiff_of_subset (subset_univ s), card_univ, Fintype.card_fin, hs.2]
    rw [hc]; simp; omega
  · intro s _ t _ h
    ext i
    have := congrFun h i
    simpa using this

noncomputable def e (m : ℕ) : ℝ := (T m : ℝ) / 2 ^ m
noncomputable def cb (k : ℕ) : ℝ := (Nat.centralBinom k : ℝ) / 4 ^ k

lemma e_succ_ge (m : ℕ) : e m + (Z m : ℝ) / 2 ^ m ≤ e (m + 1) := by
  unfold e
  rw [T_succ]
  push_cast
  rw [pow_succ]
  field_simp
  linarith

lemma e_mono (m : ℕ) : e m ≤ e (m + 1) := by
  have := e_succ_ge m
  have h0 : (0 : ℝ) ≤ (Z m : ℝ) / 2 ^ m := div_nonneg (by exact_mod_cast Z_nonneg m) (by positivity)
  linarith

lemma e_succ_even (k : ℕ) : e (2 * k) + cb k ≤ e (2 * k + 1) := by
  have h := e_succ_ge (2 * k)
  have hz : cb k ≤ (Z (2 * k) : ℝ) / 2 ^ (2 * k) := by
    unfold cb
    rw [pow_mul]; norm_num
    exact div_le_div_of_nonneg_right (by exact_mod_cast Z_even k) (by positivity)
  linarith

lemma cb_succ (k : ℕ) : (2 * k + 2 : ℝ) * cb (k + 1) = (2 * k + 1) * cb k := by
  unfold cb
  have h := Nat.succ_mul_centralBinom_succ k
  have h' : ((k : ℝ) + 1) * (Nat.centralBinom (k + 1) : ℝ) = 2 * (2 * k + 1) * Nat.centralBinom k := by
    exact_mod_cast h
  rw [pow_succ]
  field_simp
  linear_combination 2 * h'

lemma e_even_ge (k : ℕ) : 2 * k * cb k ≤ e (2 * k) := by
  induction k with
  | zero => simp [e, T]
  | succ k ih =>
    have h1 := e_succ_even k
    have h2 := e_mono (2 * k + 1)
    have h3 := cb_succ k
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring]
    push_cast
    linarith

lemma cb_pos (k : ℕ) : 0 < cb k := by
  unfold cb; exact div_pos (by exact_mod_cast Nat.centralBinom_pos k) (by positivity)

lemma cb_sq (k : ℕ) (hk : 1 ≤ k) : 1 ≤ 4 * k * cb k ^ 2 := by
  induction k, hk using Nat.le_induction with
  | base => norm_num [cb, Nat.centralBinom]
  | succ k hk ih =>
    have h3 := cb_succ k
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hc : cb (k + 1) = (2 * k + 1) / (2 * k + 2) * cb k := by
      field_simp; linarith
    rw [hc]
    push_cast
    have hq : (4 * ((k : ℝ) + 1) * ((2 * k + 1) / (2 * k + 2) * cb k) ^ 2) =
        (2 * k + 1) ^ 2 / (k + 1) * cb k ^ 2 := by
      field_simp; ring
    rw [hq]
    have : (4 * k : ℝ) ≤ (2 * k + 1) ^ 2 / (k + 1) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith
    nlinarith [sq_nonneg (cb k)]

lemma e_ge (m : ℕ) : Real.sqrt (m / 2) ≤ e m := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
  · have h := e_even_ge k
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp [e, T]
    · have hs := cb_sq k hk
      have hcb := cb_pos k
      refine le_trans ?_ h
      rw [Real.sqrt_le_left (by positivity)]
      push_cast
      nlinarith
  · have h := e_even_ge k
    have h1 := e_succ_even k
    have hcb := cb_pos k
    refine le_trans ?_ (show (2 * k + 1) * cb k ≤ e (2 * k + 1) by linarith)
    rw [Real.sqrt_le_left (by positivity)]
    push_cast
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; norm_num [cb]
    · have hs := cb_sq k hk
      have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith

end KHLAux

open KHLAux

theorem solution (m : ℕ) :
    Real.sqrt (m / 2) ≤
      (∑ ε : Fin m → Bool, |∑ k, (if ε k then (1 : ℝ) else -1)|) / 2 ^ m := by
  have h := e_ge m
  unfold e T at h
  convert h using 2
  push_cast
  refine sum_congr rfl fun ε _ => ?_
  simp only [Sz]
  push_cast
  rfl
