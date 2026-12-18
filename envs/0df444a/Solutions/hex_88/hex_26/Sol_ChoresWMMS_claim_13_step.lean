-- Prove2me | solution 1 for ChoresWMMS.claim_13_step
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:59:32.831832+00:00
-- url     : https://prove2.me/submissions/3ed4bce9-ece8-48e6-a27b-0b1a6a423975

import Definitions.hex_2b.hex_5c.Def_ChoresWMMS_LowerBound

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace ChoresWMMS
open Finset

namespace C13S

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

lemma fin_count (a t : ℕ) : (∑ p : Fin a, if p.val < t then 1 else 0 : ℕ) = min t a := by
  rw [Fin.sum_univ_eq_sum_range (fun n => if n < t then 1 else 0) a]
  induction a with
  | zero => simp
  | succ a ih => rw [Finset.sum_range_succ, ih]; split_ifs <;> omega

lemma card_M2 {k i : ℕ} (hi2 : 2 ≤ i) (hik : i ≤ k) :
    (univ.filter (fun x : T4Item k => T4.isM2 i x = true)).card = (2 ^ k) ^ (i - 1) := by
  rw [Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sigma]
  simp only [Fintype.sum_sum_type, T4.isM2]
  simp only [Finset.univ_unique, Bool.false_eq_true, if_false,
    Finset.sum_const_zero, zero_add, decide_eq_true_eq, Finset.sum_singleton]
  rw [Finset.sum_eq_single (⟨i - 2, by omega⟩ : Fin (k - 1))]
  · simp only [show i - 2 + 2 = i by omega, if_true, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_one]
    rw [show i - 2 + 1 = i - 1 by omega]
  · intro g _ hg
    have : g.val ≠ i - 2 := fun h => hg (Fin.ext h)
    simp [show ¬ (g.val + 2 = i) by omega]
  · simp

def inT (i : ℕ) {k : ℕ} (x : T4Item k) : Prop := T4.inB i x = true ∧ T4.itemGroup x = i

instance (i : ℕ) {k : ℕ} : DecidablePred (inT i (k := k)) := fun x => by
  unfold inT; infer_instance

lemma card_T {k i : ℕ} (hi2 : 2 ≤ i) (hik : i ≤ k) :
    (univ.filter (fun x : T4Item k => inT i x)).card = T4.tSize k i := by
  rw [Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sigma]
  have hunit : (∑ u : Unit, if inT i (Sum.inl u : T4Item k) then 1 else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro u _
    rw [if_neg]
    rintro ⟨_, h⟩
    simp only [T4.itemGroup] at h
    omega
  rw [hunit, zero_add]
  have hinner : ∀ g : Fin (k - 1),
      (∑ y : Fin ((2 ^ k) ^ (g.val + 1) / 2) ⊕ Fin ((2 ^ k) ^ (g.val + 1)),
        if inT i (Sum.inr ⟨g, y⟩ : T4Item k) then 1 else 0) =
      if g.val + 2 = i then T4.tSize k i else 0 := by
    intro g
    rw [Fintype.sum_sum_type]
    by_cases h : g.val + 2 = i
    · have hc := fin_count ((2 ^ k) ^ (g.val + 1) / 2) (T4.tSize k i)
      have ht : T4.tSize k i ≤ (2 ^ k) ^ (g.val + 1) / 2 := by
        unfold T4.tSize; rw [show g.val + 1 = i - 1 by omega]; omega
      have e1 : ∀ q : Fin ((2 ^ k) ^ (g.val + 1) / 2),
          (if inT i (Sum.inr ⟨g, Sum.inl q⟩ : T4Item k) then 1 else 0) =
            (if q.val < T4.tSize k i then 1 else 0) := by
        intro q
        simp [inT, T4.inB, T4.itemGroup, h]
      have e2 : ∀ q : Fin ((2 ^ k) ^ (g.val + 1)),
          (if inT i (Sum.inr ⟨g, Sum.inr q⟩ : T4Item k) then 1 else 0) = 0 := by
        intro q
        simp [inT, T4.inB, T4.itemGroup, h]
      rw [Finset.sum_congr rfl (fun q _ => e1 q), Finset.sum_congr rfl (fun q _ => e2 q), hc,
        min_eq_left ht, if_pos h]
      simp
    · rw [if_neg h]
      have e1 : ∀ y : Fin ((2 ^ k) ^ (g.val + 1) / 2) ⊕ Fin ((2 ^ k) ^ (g.val + 1)),
          (if inT i (Sum.inr ⟨g, y⟩ : T4Item k) then 1 else 0) = 0 := by
        intro y
        rw [if_neg]
        rintro ⟨_, h2⟩
        rcases y with q | q <;> simp only [T4.itemGroup] at h2 <;> exact h h2
      rw [Finset.sum_congr rfl (fun q _ => e1 (Sum.inl q)),
        Finset.sum_congr rfl (fun q _ => e1 (Sum.inr q))]
      simp
  rw [Finset.sum_congr rfl (fun g _ => hinner g)]
  rw [Finset.sum_eq_single (⟨i - 2, by omega⟩ : Fin (k - 1))]
  · simp [show i - 2 + 2 = i by omega]
  · intro g _ hg
    have : g.val ≠ i - 2 := fun h => hg (Fin.ext h)
    rw [if_neg (by omega)]
  · simp

lemma cost_M2_own {k p : ℕ} (x : T4Item k) (h : T4.isM2 p x = true) :
    T4.cost k p x = T4.weight k p := by
  rcases x with _ | ⟨g, _ | _⟩ <;> simp [T4.isM2] at h
  simp only [T4.cost]
  rw [if_neg (by omega), if_pos h]

lemma cost_M2_next {k p : ℕ} (x : T4Item k) (h : T4.isM2 (p + 1) x = true) :
    T4.cost k p x = T4.weight k (p + 1) / 2 := by
  rcases x with _ | ⟨g, _ | _⟩ <;> simp [T4.isM2] at h
  simp only [T4.cost]
  rw [if_neg (by omega), if_neg (by omega), show (g : ℕ) + 2 = p + 1 by omega]

lemma cost_T_next {k p : ℕ} (x : T4Item k) (h : inT (p + 1) x) :
    T4.cost k p x = T4.weight k (p + 1) := by
  obtain ⟨h1, h2⟩ := h
  rcases x with _ | ⟨g, _ | _⟩
  · simp only [T4.inB, T4.itemGroup, decide_eq_true_eq] at h1 h2
    omega
  · simp only [T4.itemGroup] at h2
    simp only [T4.cost]
    rw [if_neg (by omega), if_neg (by omega), h2]
  · simp only [T4.inB, T4.itemGroup, decide_eq_true_eq] at h1 h2
    omega

end C13S

end ChoresWMMS

open ChoresWMMS ChoresWMMS.C13S Finset in
theorem solution (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (k : ℕ) (hk : 4 / ε ^ 2 < k)
    (p : ℕ) (hp2 : 2 ≤ p) (hpk : p ≤ k - 1) (βprev βp : ℝ) :
    (∑ x ∈ Finset.univ.filter (fun x : T4Item k => T4.isM2 p x = true), T4.cost k p x) =
        2 ^ (p - 2) ∧
      (∑ x ∈ Finset.univ.filter (fun x : T4Item k => T4.isM2 (p + 1) x = true), T4.cost k p x) =
        2 ^ (p - 2) ∧
      (1 - 4 / (2 : ℝ) ^ k) * 2 ^ (p - 2) ≤
        ∑ x ∈ Finset.univ.filter
          (fun x : T4Item k => T4.inB (p + 1) x = true ∧ T4.itemGroup x = p + 1), T4.cost k p x ∧
      2 - 4 / (2 : ℝ) ^ k + βp - βprev ≤
        ((1 - βprev) * (∑ x ∈ Finset.univ.filter (fun x : T4Item k => T4.isM2 p x = true),
            T4.cost k p x) +
          (∑ x ∈ Finset.univ.filter
            (fun x : T4Item k => T4.inB (p + 1) x = true ∧ T4.itemGroup x = p + 1), T4.cost k p x) +
          βp * (∑ x ∈ Finset.univ.filter (fun x : T4Item k => T4.isM2 (p + 1) x = true),
            T4.cost k p x)) / 2 ^ (p - 2) := by
  have he2 : ε ^ 2 < 1 := by nlinarith
  have h4 : (4 : ℝ) < 4 / ε ^ 2 := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  have hk5 : 5 ≤ k := by
    have : (4 : ℝ) < k := lt_trans h4 hk
    exact_mod_cast this
  have hk1 : 1 ≤ k := by omega
  set D : ℝ := (2 : ℝ) ^ k with hDdef
  have hD32 : (32 : ℝ) ≤ D := by
    rw [hDdef]
    calc (32 : ℝ) = 2 ^ 5 := by norm_num
      _ ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) hk5
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 2 := ⟨p - 2, by omega⟩
  simp only [show n + 2 - 2 = n by omega]
  have hDpos : 0 < D := by linarith
  have hwp : T4.weight k (n + 2) = 2 ^ n / D ^ (n + 1) := by
    simp only [T4.weight, if_neg (show n + 2 ≠ 1 by omega),
      show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega]
    rw [hDdef]
  have hwq : T4.weight k (n + 2 + 1) = 2 ^ (n + 1) / D ^ (n + 2) := by
    simp only [T4.weight, if_neg (show n + 2 + 1 ≠ 1 by omega),
      show n + 2 + 1 - 1 = n + 2 by omega, show n + 2 + 1 - 2 = n + 1 by omega]
    rw [hDdef]
  -- V1
  have V1 : (∑ x ∈ univ.filter (fun x : T4Item k => T4.isM2 (n + 2) x = true), T4.cost k (n + 2) x) =
      2 ^ n := by
    rw [Finset.sum_congr rfl (fun x hx => cost_M2_own x (Finset.mem_filter.mp hx).2),
      Finset.sum_const, nsmul_eq_mul, card_M2 (by omega) (by omega), hwp]
    push_cast
    rw [← hDdef]
    field_simp
  have V3 : (∑ x ∈ univ.filter (fun x : T4Item k => T4.isM2 (n + 2 + 1) x = true),
      T4.cost k (n + 2) x) = 2 ^ n := by
    rw [Finset.sum_congr rfl (fun x hx => cost_M2_next x (Finset.mem_filter.mp hx).2),
      Finset.sum_const, nsmul_eq_mul, card_M2 (by omega) (by omega), hwq]
    push_cast
    rw [← hDdef]
    field_simp
    ring
  -- V2
  have hS := sum_bound hk1 (by linarith) (n + 1)
  have hSle : (∑ j ∈ Ico 1 (n + 1 + 2), (T4.blockSize k j : ℝ)) ≤ 2 * D ^ (n + 1) := by
    refine hS.trans ?_
    rw [div_le_iff₀ (by linarith)]
    have : 0 < D ^ (n + 1) := by positivity
    rw [pow_succ D (n + 1)]
    nlinarith
  have hev : (2 ^ k) ^ (n + 2) % 2 = 0 := by
    have : 2 ∣ (2 ^ k) ^ (n + 2) := dvd_pow (dvd_pow_self 2 (by omega)) (by omega)
    omega
  have hhalf : ((((2 ^ k) ^ (n + 2) / 2 : ℕ)) : ℝ) = D ^ (n + 2) / 2 := by
    rw [Nat.cast_div (by omega) (by norm_num)]; push_cast; rfl
  have hSnat : ∑ j ∈ Ico 1 (n + 2 + 1), T4.blockSize k j ≤ (2 ^ k) ^ (n + 2) / 2 := by
    have : ((∑ j ∈ Ico 1 (n + 2 + 1), T4.blockSize k j : ℕ) : ℝ) ≤
        ((((2 ^ k) ^ (n + 2) / 2 : ℕ)) : ℝ) := by
      rw [hhalf]; push_cast
      have : 2 * D ^ (n + 1) ≤ D ^ (n + 2) / 2 := by
        rw [le_div_iff₀ (by norm_num), pow_succ D (n + 1)]
        have : 0 < D ^ (n + 1) := by positivity
        nlinarith
      linarith
    exact_mod_cast this
  have htS : (T4.tSize k (n + 2 + 1) : ℝ) =
      D ^ (n + 2) / 2 - ∑ j ∈ Ico 1 (n + 2 + 1), (T4.blockSize k j : ℝ) := by
    unfold T4.tSize
    rw [show n + 2 + 1 - 1 = n + 2 by omega, Nat.cast_sub hSnat, hhalf]
    push_cast; rfl
  have V2 : (1 - 4 / D) * 2 ^ n ≤
      ∑ x ∈ univ.filter (fun x : T4Item k => T4.inB (n + 2 + 1) x = true ∧
        T4.itemGroup x = n + 2 + 1), T4.cost k (n + 2) x := by
    have hset : univ.filter (fun x : T4Item k => T4.inB (n + 2 + 1) x = true ∧
        T4.itemGroup x = n + 2 + 1) = univ.filter (fun x : T4Item k => inT (n + 2 + 1) x) := by
      exact Finset.filter_congr (fun x _ => Iff.rfl)
    rw [hset, Finset.sum_congr rfl (fun x hx => cost_T_next x (Finset.mem_filter.mp hx).2),
      Finset.sum_const, nsmul_eq_mul, card_T (by omega) (by omega), htS, hwq]
    rw [show (n + 1 + 2) = n + 2 + 1 by omega] at hSle
    set S := ∑ j ∈ Ico 1 (n + 2 + 1), (T4.blockSize k j : ℝ)
    have hDn : 0 < D ^ (n + 1) := by positivity
    have e1 : (D ^ (n + 2) / 2 - S) * (2 ^ (n + 1) / D ^ (n + 2)) =
        2 ^ n - S * 2 ^ (n + 1) / D ^ (n + 2) := by
      field_simp; ring
    rw [e1]
    have e2 : S * 2 ^ (n + 1) / D ^ (n + 2) ≤ 4 / D * 2 ^ n := by
      rw [div_le_iff₀ (by positivity)]
      have : 4 / D * 2 ^ n * D ^ (n + 2) = 2 * 2 ^ (n + 1) * D ^ (n + 1) := by
        field_simp; ring
      rw [this]
      have : (0 : ℝ) < 2 ^ (n + 1) := by positivity
      nlinarith
    linarith
  refine ⟨V1, V3, V2, ?_⟩
  rw [V1, V3, le_div_iff₀ (by positivity)]
  nlinarith
