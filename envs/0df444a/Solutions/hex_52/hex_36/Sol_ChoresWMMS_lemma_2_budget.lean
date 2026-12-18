-- Prove2me | solution 1 for ChoresWMMS.lemma_2_budget
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:26:28.885563+00:00
-- url     : https://prove2.me/submissions/4a713673-5da5-4760-b6fb-9e6b920906ae

import Definitions.hex_2b.hex_5c.Def_ChoresWMMS_LowerBound

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ChoresWMMS
open Finset

namespace L2B

lemma blockSize_cast {k j : ℕ} (hk : 1 ≤ k) (hj : 2 ≤ j) :
    (T4.blockSize k j : ℝ) = 3 / 2 * ((2 : ℝ) ^ k) ^ (j - 1) := by
  unfold T4.blockSize
  rw [if_neg (by omega)]
  have hdvd : 2 ∣ 3 * (2 ^ k) ^ (j - 1) :=
    Dvd.dvd.mul_left (dvd_pow (dvd_pow_self 2 (by omega)) (by omega)) 3
  rw [Nat.cast_div hdvd (by norm_num)]
  push_cast
  ring

lemma sum_bound {k : ℕ} (hk : 1 ≤ k) (hD : (1 : ℝ) < 2 ^ k) (n : ℕ) :
    (∑ j ∈ Ico 1 (n + 2), (T4.blockSize k j : ℝ)) ≤
      3 / 2 * ((2 : ℝ) ^ k) ^ (n + 1) / ((2 : ℝ) ^ k - 1) := by
  set D : ℝ := (2 : ℝ) ^ k with hDdef
  have hD1 : 0 < D - 1 := by linarith
  induction n with
  | zero =>
    simp only [zero_add, Nat.reduceAdd]
    rw [show Ico 1 2 = {1} by rfl, Finset.sum_singleton]
    simp only [T4.blockSize, if_true, Nat.cast_one, pow_one]
    rw [le_div_iff₀ hD1]
    nlinarith
  | succ n ih =>
    rw [Finset.sum_Ico_succ_top (by omega), blockSize_cast hk (by omega)]
    have h : 3 / 2 * D ^ (n + 1) / (D - 1) + 3 / 2 * D ^ (n + 2 - 1) =
        3 / 2 * D ^ (n + 1 + 1) / (D - 1) := by
      rw [show n + 2 - 1 = n + 1 by omega]
      field_simp
      ring
    rw [← h]
    linarith

lemma even_pow {k n : ℕ} (hk : 1 ≤ k) : (2 ^ k) ^ (n + 1) % 2 = 0 := by
  have : 2 ∣ (2 ^ k) ^ (n + 1) := dvd_pow (dvd_pow_self 2 (by omega)) (by omega)
  omega

lemma fin_count (a t : ℕ) : (∑ p : Fin a, if p.val < t then 1 else 0 : ℕ) = min t a := by
  rw [Fin.sum_univ_eq_sum_range (fun n => if n < t then 1 else 0) a]
  induction a with
  | zero => simp
  | succ a ih => rw [Finset.sum_range_succ, ih]; split_ifs <;> omega

lemma card_B {k i : ℕ} (hi2 : 2 ≤ i) (hik : i ≤ k)
    (ht : T4.tSize k i ≤ (2 ^ k) ^ (i - 1) / 2) :
    (univ.filter (fun x : T4Item k => T4.inB i x = true)).card =
      1 + (∑ n ∈ range (i - 2), ((2 ^ k) ^ (n + 1) / 2 + (2 ^ k) ^ (n + 1))) + T4.tSize k i := by
  rw [Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sigma]
  have hunit : (∑ u : Unit, if T4.inB i (Sum.inl u : T4Item k) = true then 1 else 0) = 1 := by
    simp [T4.inB, show 1 < i by omega]
  rw [hunit]
  have hinner : ∀ g : Fin (k - 1),
      (∑ y : Fin ((2 ^ k) ^ (g.val + 1) / 2) ⊕ Fin ((2 ^ k) ^ (g.val + 1)),
        if T4.inB i (Sum.inr ⟨g, y⟩ : T4Item k) = true then 1 else 0) =
      (if g.val + 2 < i then (2 ^ k) ^ (g.val + 1) / 2 + (2 ^ k) ^ (g.val + 1) else 0) +
        (if g.val + 2 = i then T4.tSize k i else 0) := by
    intro g
    rw [Fintype.sum_sum_type]
    simp only [T4.inB]
    rcases lt_trichotomy (g.val + 2) i with h | h | h
    · simp [h, show g.val + 2 ≠ i by omega]
    · have hc := fin_count ((2 ^ k) ^ (g.val + 1) / 2) (T4.tSize k i)
      have hgi : g.val + 1 = i - 1 := by omega
      rw [hgi] at hc
      simp only [h, lt_irrefl, decide_false, Bool.false_or, decide_true, Bool.true_and,
        decide_eq_true_eq, if_false, if_true, zero_add, Bool.false_eq_true,
        Finset.sum_const_zero, add_zero]
      rw [hgi, hc, min_eq_left ht]
    · simp [show ¬ g.val + 2 < i by omega, show g.val + 2 ≠ i by omega,
        show ¬ (g.val + 2 = i) by omega]
  rw [Finset.sum_congr rfl (fun g _ => hinner g)]
  rw [Fin.sum_univ_eq_sum_range
    (fun n => (if n + 2 < i then (2 ^ k) ^ (n + 1) / 2 + (2 ^ k) ^ (n + 1) else 0) +
      (if n + 2 = i then T4.tSize k i else 0)) (k - 1)]
  rw [Finset.sum_add_distrib, ← Finset.sum_filter]
  have hf : (range (k - 1)).filter (fun n => n + 2 < i) = range (i - 2) := by
    ext n; simp; omega
  rw [hf]
  have hs : (∑ n ∈ range (k - 1), if n + 2 = i then T4.tSize k i else 0) = T4.tSize k i := by
    rw [Finset.sum_eq_single (i - 2)]
    · rw [if_pos (by omega)]
    · intro b _ hb; rw [if_neg (by omega)]
    · intro h; simp at h; omega
  rw [hs]
  ring

lemma cost_B {k i : ℕ} (hi2 : 2 ≤ i) (x : T4Item k) (h : T4.inB i x = true) :
    T4.cost k i x = 2 * T4.weight k i := by
  rcases x with _ | ⟨g, p | q⟩
  · simp only [T4.cost]; rw [if_neg (by omega)]
  · simp only [T4.inB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [T4.cost]
    rcases h with h | ⟨h1, h2⟩
    · rw [if_pos h]
    · rw [if_neg (by omega), if_pos h1, if_pos h2]
  · simp only [T4.inB, decide_eq_true_eq] at h
    simp only [T4.cost]; rw [if_pos h]

lemma weights_sum (k n : ℕ) :
    (∑ j ∈ Ico 1 (n + 2), ((2 : ℝ) ^ k) ^ (j - 1) * T4.weight k j) = 2 ^ n := by
  induction n with
  | zero =>
    rw [show Ico 1 2 = {1} by rfl, Finset.sum_singleton]
    simp [T4.weight]
  | succ n ih =>
    rw [Finset.sum_Ico_succ_top (by omega), ih]
    simp only [T4.weight, if_neg (show n + 2 ≠ 1 by omega),
      show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega]
    have : ((2 : ℝ) ^ k) ^ (n + 1) ≠ 0 := by positivity
    field_simp
    ring

end L2B

end ChoresWMMS

open ChoresWMMS ChoresWMMS.L2B Finset in
theorem solution (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (k : ℕ) (hk : 4 / ε ^ 2 < k)
    (i : ℕ) (hi2 : 2 ≤ i) (hik : i ≤ k) :
    (∑ j ∈ Finset.Ico 1 i, ((2 : ℝ) ^ k) ^ (j - 1) * T4.weight k j) = 2 ^ (i - 2) ∧
      (Finset.univ.filter (fun x : T4Item k => T4.inB i x = true)).card = (2 ^ k) ^ (i - 1) / 2 ∧
      (2 : ℝ) ^ (i - 2) = 2 * T4.weight k i * (((2 ^ k) ^ (i - 1) / 2 : ℕ) : ℝ) ∧
      2 * T4.weight k i * (((2 ^ k) ^ (i - 1) / 2 : ℕ) : ℝ) =
        ∑ x ∈ Finset.univ.filter (fun x : T4Item k => T4.inB i x = true), T4.cost k i x := by
  have he2 : ε ^ 2 < 1 := by nlinarith
  have h4 : (4 : ℝ) < 4 / ε ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  have hk5 : 5 ≤ k := by
    have : (4 : ℝ) < k := lt_trans h4 hk
    exact_mod_cast this
  have hk1 : 1 ≤ k := by omega
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 2 := ⟨i - 2, by omega⟩
  simp only [show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega]
  set D : ℝ := (2 : ℝ) ^ k with hDdef
  have hD32 : (32 : ℝ) ≤ D := by
    rw [hDdef]
    calc (32 : ℝ) = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk5
  have hev := even_pow (n := n) hk1
  have hhalf : ((((2 ^ k) ^ (n + 1) / 2 : ℕ)) : ℝ) = D ^ (n + 1) / 2 := by
    rw [Nat.cast_div (by omega) (by norm_num)]; push_cast; rfl
  -- S ≤ n_i / 2
  have hS : ∑ j ∈ Ico 1 (n + 2), T4.blockSize k j ≤ (2 ^ k) ^ (n + 1) / 2 := by
    have hb := sum_bound hk1 (by linarith) n
    have hle : 3 / 2 * D ^ (n + 1) / (D - 1) ≤ D ^ (n + 1) / 2 := by
      rw [div_le_iff₀ (by linarith)]
      have : 0 < D ^ (n + 1) := by positivity
      nlinarith
    have : ((∑ j ∈ Ico 1 (n + 2), T4.blockSize k j : ℕ) : ℝ) ≤
        ((((2 ^ k) ^ (n + 1) / 2 : ℕ)) : ℝ) := by
      rw [hhalf]; push_cast; linarith
    exact_mod_cast this
  have hSdecomp : ∑ j ∈ Ico 1 (n + 2), T4.blockSize k j =
      1 + ∑ m ∈ range n, ((2 ^ k) ^ (m + 1) / 2 + (2 ^ k) ^ (m + 1)) := by
    rw [Finset.sum_Ico_eq_sum_range, show n + 2 - 1 = n + 1 by omega, Finset.sum_range_succ']
    simp only [add_zero, T4.blockSize, if_true]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro m _
    rw [if_neg (by omega), show 1 + (m + 1) - 1 = m + 1 by omega]
    have := even_pow (n := m) hk1
    omega
  have htS : T4.tSize k (n + 2) = (2 ^ k) ^ (n + 1) / 2 - ∑ j ∈ Ico 1 (n + 2), T4.blockSize k j := by
    unfold T4.tSize; rw [show n + 2 - 1 = n + 1 by omega]
  have hcard : (Finset.univ.filter (fun x : T4Item k => T4.inB (n + 2) x = true)).card =
      (2 ^ k) ^ (n + 1) / 2 := by
    have ht' : T4.tSize k (n + 2) ≤ (2 ^ k) ^ (n + 2 - 1) / 2 := by
      rw [htS, show n + 2 - 1 = n + 1 by omega]; omega
    rw [card_B (by omega) (by omega) ht', show n + 2 - 2 = n by omega]
    rw [htS]
    omega
  have hw : T4.weight k (n + 2) = 2 ^ n / D ^ (n + 1) := by
    simp only [T4.weight, if_neg (show n + 2 ≠ 1 by omega),
      show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega]
    rw [hDdef]
  refine ⟨weights_sum k n, hcard, ?_, ?_⟩
  · rw [hhalf, hw]
    have : D ^ (n + 1) ≠ 0 := by positivity
    field_simp
  · rw [Finset.sum_congr rfl (fun x hx => cost_B (by omega) x (Finset.mem_filter.mp hx).2),
      Finset.sum_const, hcard, nsmul_eq_mul]
    ring
