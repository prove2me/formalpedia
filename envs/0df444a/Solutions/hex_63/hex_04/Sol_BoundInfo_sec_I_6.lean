-- Prove2me | solution 1 for BoundInfo.sec_I_6
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:25:21.98193+00:00
-- url     : https://prove2.me/submissions/d1717210-b3c9-4b0d-bb7a-eea37830cc52

import Mathlib
import Definitions.hex_8b.hex_bf.Def_BoundInfo_Horodecki

set_option autoImplicit false

open Classical

open BoundInfo

noncomputable def Wsum (g : ZMod 3 → ℝ) (m : ℕ) (j : ZMod 3) : ℝ :=
  ∑ u : Fin m → ZMod 3, if ∑ i, u i = j then ∏ i, g (u i) else 0

lemma Wsum_succ (g : ZMod 3 → ℝ) (m : ℕ) (j : ZMod 3) :
    Wsum g (m + 1) j = ∑ k : ZMod 3, g k * Wsum g m (j - k) := by
  unfold Wsum
  rw [← (Fin.consEquiv (fun _ : Fin (m+1) => ZMod 3)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.cons_succ]
  by_cases h : ∑ i, u i = j - k
  · rw [if_pos h, if_pos (by rw [h]; ring)]
  · rw [if_neg h, if_neg (fun h' => h (by rw [← h']; ring))]; simp

lemma Wsum_zero (g : ZMod 3 → ℝ) (j : ZMod 3) : Wsum g 0 j = if j = 0 then 1 else 0 := by
  unfold Wsum
  simp [eq_comm]

lemma prod_eq_counts {m : ℕ} (g : ZMod 3 → ℝ) (u : Fin m → ZMod 3) :
    ∏ i, g (u i) = g 0 ^ symCount u 0 * g 1 ^ symCount u 1 * g 2 ^ symCount u 2 := by
  rw [← Finset.prod_fiberwise (Finset.univ) u (fun i => g (u i))]
  have : ∀ k : ZMod 3, ∏ i ∈ Finset.univ.filter (fun i => u i = k), g (u i) = g k ^ symCount u k := by
    intro k
    rw [Finset.prod_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2] : ∀ i ∈ Finset.univ.filter (fun i => u i = k), g (u i) = g k)]
    rw [Finset.prod_const]; rfl
  simp only [this]
  rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} from by decide]
  rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
  ring

lemma S_eq (α : ℝ) (m r : ℕ) (j : ZMod 3) :
    residueSumS α m r j = Wsum (fun k => if k = 0 then 2 ^ r else if k = 1 then α ^ r else (5 - α) ^ r) m j := by
  unfold residueSumS Wsum residueClass residue
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [prod_eq_counts (fun k => if k = 0 then 2 ^ r else if k = 1 then α ^ r else (5 - α) ^ r) u]
  simp [show (1 : ZMod 3) ≠ 0 from by decide, show (2 : ZMod 3) ≠ 0 from by decide,
    show (2 : ZMod 3) ≠ 1 from by decide]

lemma T_eq (α : ℝ) (m r : ℕ) (j : ZMod 3) :
    residueSumT α m r j = Wsum (fun k => if k = 0 then 0 else if k = 1 then α ^ r else (5 - α) ^ r) m j := by
  unfold residueSumT Wsum residueClass residue
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases hj : ∑ i, u i = j
  · simp only [hj, if_true]
    by_cases h0 : ∀ i, u i ≠ 0
    · rw [if_pos h0, prod_eq_counts (fun k => if k = 0 then 0 else if k = 1 then α ^ r else (5 - α) ^ r) u]
      have : symCount u 0 = 0 := by
        unfold symCount
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro i _; exact h0 i
      simp [this, show (1 : ZMod 3) ≠ 0 from by decide, show (2 : ZMod 3) ≠ 0 from by decide,
        show (2 : ZMod 3) ≠ 1 from by decide]
    · rw [if_neg h0]
      push Not at h0
      obtain ⟨i, hi⟩ := h0
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [hi]
  · simp [hj]

def stp (g0 g1 g2 : ℤ) (v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (g0 * v.1 + g1 * v.2.2 + g2 * v.2.1, g0 * v.2.1 + g1 * v.1 + g2 * v.2.2,
    g0 * v.2.2 + g1 * v.2.1 + g2 * v.1)

def vecI (g0 g1 g2 : ℤ) : ℕ → ℤ × ℤ × ℤ
  | 0 => (1, 0, 0)
  | n + 1 => stp g0 g1 g2 (vecI g0 g1 g2 n)

def sel (v : ℤ × ℤ × ℤ) (j : ZMod 3) : ℤ := if j = 0 then v.1 else if j = 1 then v.2.1 else v.2.2

lemma Wsum_vec (g : ZMod 3 → ℝ) (g0 g1 g2 : ℤ) (q : ℝ) (h0 : q * g 0 = g0) (h1 : q * g 1 = g1)
    (h2 : q * g 2 = g2) (m : ℕ) :
    ∀ j : ZMod 3, q ^ m * Wsum g m j = (sel (vecI g0 g1 g2 m) j : ℝ) := by
  induction m with
  | zero =>
    intro j
    rw [Wsum_zero]
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by revert j; decide
    rcases hj with rfl | rfl | rfl <;> simp [sel, vecI, show (1 : ZMod 3) ≠ 0 from by decide, show (2 : ZMod 3) ≠ 0 from by decide, show (2 : ZMod 3) ≠ 1 from by decide]
  | succ n ih =>
    intro j
    rw [Wsum_succ]
    rw [show (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} from by decide]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    have e : ∀ k j' : ZMod 3, q ^ (n + 1) * (g k * Wsum g n j') = (q * g k) * (q ^ n * Wsum g n j') := by
      intros; ring
    rw [mul_add, mul_add, e, e, e, h0, h1, h2, ih, ih, ih]
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by revert j; decide
    rcases hj with rfl | rfl | rfl <;>
    simp [sel, vecI, stp, show (0 : ZMod 3) - 1 = 2 from by decide,
      show (0 : ZMod 3) - 2 = 1 from by decide, show (1 : ZMod 3) - 2 = 2 from by decide,
      show (2 : ZMod 3) - 1 = 1 from by decide, show (1 : ZMod 3) ≠ 0 from by decide,
      show (2 : ZMod 3) ≠ 0 from by decide, show (2 : ZMod 3) ≠ 1 from by decide] <;> ring

/-- Integer form of the criterion. -/
def critI (g0 g1 g2 : ℤ) (m : ℕ) (c : ZMod 3) : Prop :=
  sel (vecI g0 g1 g2 m) (-c) * sel (vecI g0 g1 g2 m) 0 <
    (sel (vecI g0 g1 g2 m) c - sel (vecI 0 g1 g2 m) c) ^ 2

instance (g0 g1 g2 : ℤ) (m : ℕ) (c : ZMod 3) : Decidable (critI g0 g1 g2 m c) := by
  unfold critI; infer_instance

lemma crit_iff (α : ℝ) (m r : ℕ) (c : ZMod 3) (q : ℕ) (hq : 0 < q) (a b : ℤ)
    (ha : (q : ℝ) * α = a) (hb : (q : ℝ) * (5 - α) = b) :
    ParityCriterion α m r c ↔ critI ((2 * q) ^ r) (a ^ r) (b ^ r) m c := by
  have hQ : (0 : ℝ) < ((q : ℝ) ^ r) ^ m := by positivity
  have hS : ∀ j, ((q : ℝ) ^ r) ^ m * residueSumS α m r j =
      (sel (vecI ((2 * q) ^ r) (a ^ r) (b ^ r) m) j : ℝ) := by
    intro j
    rw [S_eq]
    apply Wsum_vec
    · simp; rw [← mul_pow]; ring
    · simp [show (1 : ZMod 3) ≠ 0 from by decide]; rw [← mul_pow, ha]
    · simp [show (2 : ZMod 3) ≠ 0 from by decide, show (2 : ZMod 3) ≠ 1 from by decide]
      rw [← mul_pow, hb]
  have hT : ∀ j, ((q : ℝ) ^ r) ^ m * residueSumT α m r j =
      (sel (vecI 0 (a ^ r) (b ^ r) m) j : ℝ) := by
    intro j
    rw [T_eq]
    apply Wsum_vec
    · simp
    · simp [show (1 : ZMod 3) ≠ 0 from by decide]; rw [← mul_pow, ha]
    · simp [show (2 : ZMod 3) ≠ 0 from by decide, show (2 : ZMod 3) ≠ 1 from by decide]
      rw [← mul_pow, hb]
  unfold ParityCriterion critI
  rw [← @Int.cast_lt ℝ]
  push_cast
  rw [← hS, ← hS, ← hS, ← hT]
  constructor
  · intro h
    have := mul_lt_mul_of_pos_left h (mul_pos hQ hQ)
    nlinarith [this]
  · intro h
    have h' : (((q : ℝ) ^ r) ^ m * ((q : ℝ) ^ r) ^ m) * (residueSumS α m r (-c) * residueSumS α m r 0) <
        (((q : ℝ) ^ r) ^ m * ((q : ℝ) ^ r) ^ m) * (residueSumS α m r c - residueSumT α m r c) ^ 2 := by
      nlinarith [h]
    exact lt_of_mul_lt_mul_left h' (mul_pos hQ hQ).le

theorem solution :
    ParityCriterion (18 / 5) 5 3 1 ∧ ¬ ParityCriterion (18 / 5) 5 3 2 ∧
    ParityCriterion (7 / 2) 6 4 2 ∧ ¬ ParityCriterion (7 / 2) 6 4 1 ∧
    ParityCriterion (16 / 5) 119 10 1 ∧ ¬ ParityCriterion (16 / 5) 119 10 2 ∧
    ParityCriterion 4 5 2 1 ∧ ParityCriterion (9 / 2) 5 1 1 ∧ ParityCriterion 5 5 1 1 ∧
    repeatSet 1 (residueClass 2 0) = twoCopyL ∧
    repeatSet 1 (residueClass 2 1) = twoCopyShift 1 ∧
    repeatSet 1 (residueClass 2 2) = twoCopyShift 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [crit_iff (18 / 5) 5 3 1 5 (by norm_num) 18 7 (by norm_num) (by norm_num)]
    decide +kernel
  · rw [crit_iff (18 / 5) 5 3 2 5 (by norm_num) 18 7 (by norm_num) (by norm_num)]
    decide +kernel
  · rw [crit_iff (7 / 2) 6 4 2 2 (by norm_num) 7 3 (by norm_num) (by norm_num)]
    decide +kernel
  · rw [crit_iff (7 / 2) 6 4 1 2 (by norm_num) 7 3 (by norm_num) (by norm_num)]
    decide +kernel
  · rw [crit_iff (16 / 5) 119 10 1 5 (by norm_num) 16 9 (by norm_num) (by norm_num)]
    decide +kernel
  · rw [crit_iff (16 / 5) 119 10 2 5 (by norm_num) 16 9 (by norm_num) (by norm_num)]
    decide +kernel
  · rw [crit_iff 4 5 2 1 1 (by norm_num) 4 1 (by norm_num) (by norm_num)]
    decide +kernel
  · rw [crit_iff (9 / 2) 5 1 1 2 (by norm_num) 9 1 (by norm_num) (by norm_num)]
    decide +kernel
  · rw [crit_iff 5 5 1 1 1 (by norm_num) 5 0 (by norm_num) (by norm_num)]
    decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
