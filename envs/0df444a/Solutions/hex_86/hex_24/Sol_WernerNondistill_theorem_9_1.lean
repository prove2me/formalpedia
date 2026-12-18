-- Prove2me | solution 1 for WernerNondistill.theorem_9_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T06:53:37.893012+00:00
-- url     : https://prove2.me/submissions/69a194bc-b89d-426d-a2a8-82f4588f4a6e

import Mathlib
import Definitions.hex_fc.hex_a0.Def_WernerNondistill_MatrixBasics
import Definitions.hex_f4.hex_89.Def_WernerNondistill_QForm
import Definitions.hex_bf.hex_6b.Def_WernerNondistill_Gamma
import Definitions.hex_6f.hex_41.Def_WernerTwoCopy_PartialTrace
import Theorems.hex_7b.hex_4e.Thm_WernerNondistill_theorem_6_1

open Matrix
open scoped ComplexOrder
open WernerNondistill WernerTwoCopy


namespace T91

lemma pair84 {A1 A2 N T w v : ℝ} (hs : A1 + A2 ≤ 2 * N + T / 2) (hd : A1 - A2 ≤ 2 * N - T / 2)
    (hv : 0 ≤ v) (hvw : v ≤ w) : w * A1 + v * A2 ≤ 2 * w * N + v / 2 * T := by
  have h1 := mul_le_mul_of_nonneg_left hs (by linarith : (0:ℝ) ≤ (w + v) / 2)
  have h2 := mul_le_mul_of_nonneg_left hd (by linarith : (0:ℝ) ≤ (w - v) / 2)
  nlinarith

lemma pair89 {A1 A2 N T w v : ℝ} (hs : A1 + A2 ≤ 2 * N + T / 2) (hd : A1 - A2 ≤ 2 * N - T / 2)
    (hv : 0 ≤ v) (hvw : v ≤ w) : -2 * w * N + v / 2 * T ≤ -w * A1 + v * A2 := by
  have h1 := mul_le_mul_of_nonneg_left hs (by linarith : (0:ℝ) ≤ (w - v) / 2)
  have h2 := mul_le_mul_of_nonneg_left hd (by linarith : (0:ℝ) ≤ (w + v) / 2)
  nlinarith

lemma pair90 {A1 A2 N T w v : ℝ} (hd : A1 - A2 ≤ 2 * N - T / 2) (hA2 : 0 ≤ A2) (hT : 0 ≤ T)
    (hw : 0 ≤ w) (hwv : w ≤ v) : -2 * w * N ≤ -w * A1 + v * A2 := by
  have h1 := mul_le_mul_of_nonneg_left hd hw
  have h2 := mul_nonneg (by linarith : (0:ℝ) ≤ v - w) hA2
  have h3 := mul_nonneg hw hT
  nlinarith

lemma sum_compl_eq {k : ℕ} (f : Finset (Fin k) → ℝ) : ∑ J, f Jᶜ = ∑ J, f J :=
  Fintype.sum_equiv (Function.Involutive.toPerm _ compl_involutive) _ _ (fun _ => rfl)

lemma card_compl_fin {k : ℕ} (J : Finset (Fin k)) : Jᶜ.card = k - J.card := by
  rw [Finset.card_compl, Fintype.card_fin]

lemma card_le_fin {k : ℕ} (J : Finset (Fin k)) : J.card ≤ k := by
  have := Finset.card_le_univ J
  rwa [Fintype.card_fin] at this

lemma sum_card {k : ℕ} (h : ℕ → ℝ) :
    ∑ J : Finset (Fin k), h J.card = ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * h j := by
  rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card]
  simp [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma sum_range_two_mul (g : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range (2 * n), g j = ∑ l ∈ Finset.range n, (g (2 * l) + g (2 * l + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]
    ring

lemma sum_range_reflect_mid (g : ℕ → ℝ) (m : ℕ) :
    ∑ j ∈ Finset.range (2 * m + 1), g j = ∑ j ∈ Finset.range m, (g j + g (2 * m - j)) + g m := by
  rw [show 2 * m + 1 = m + (m + 1) by ring, Finset.sum_range_add, Finset.sum_range_succ',
    Finset.sum_add_distrib]
  have h := Finset.sum_range_reflect (fun x => g (m + (x + 1))) m
  rw [← h]
  have : ∑ j ∈ Finset.range m, g (m + (m - 1 - j + 1)) = ∑ j ∈ Finset.range m, g (2 * m - j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.mp hj
    congr 1; omega
  rw [this]; simp only [add_zero]; ring

section odd

lemma comb_odd (k m : ℕ) (hkdef : k = 2 * m + 1) (hm : 1 ≤ m) (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2)
    (A : Finset (Fin k) → ℝ) (N T : ℝ)
    (hS : ∀ J, A J + A Jᶜ ≤ 2 * N + T / 2) (hD : ∀ J, A J - A Jᶜ ≤ 2 * N - T / 2)
    (hA : ∀ J, 0 ≤ A J) (h0 : A ∅ = N) (hU : A Finset.univ = T) (hT0 : 0 ≤ T) :
    pPoly k a * N ≤ ∑ J : Finset (Fin k), (-a) ^ J.card * A J := by
  have hkodd : Odd k := ⟨m, hkdef⟩
  -- pairing with the complement
  have hpair : ∑ J : Finset (Fin k), (-a) ^ J.card * A J =
      ∑ J : Finset (Fin k), (if Odd J.card then (-a) ^ J.card * A J + (-a) ^ (k - J.card) * A Jᶜ
        else 0) := by
    have hsplit : ∑ J : Finset (Fin k), (-a) ^ J.card * A J =
        ∑ J : Finset (Fin k), (if Odd J.card then (-a) ^ J.card * A J else 0) +
        ∑ J : Finset (Fin k), (if Odd J.card then 0 else (-a) ^ J.card * A J) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun J _ => ?_
      split_ifs <;> simp
    have hcomp : ∑ J : Finset (Fin k), (if Odd J.card then 0 else (-a) ^ J.card * A J) =
        ∑ J : Finset (Fin k), (if Odd J.card then (-a) ^ (k - J.card) * A Jᶜ else 0) := by
      rw [← sum_compl_eq (fun J => if Odd J.card then 0 else (-a) ^ J.card * A J)]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [card_compl_fin]
      have hJ : J.card ≤ k := card_le_fin J
      by_cases h : Odd J.card
      · have h' : ¬ Odd (k - J.card) := by
          rw [Nat.odd_iff] at h ⊢; omega
        rw [if_neg h', if_pos h]
      · have h' : Odd (k - J.card) := by
          rw [Nat.odd_iff] at h ⊢; omega
        rw [if_pos h', if_neg h]
    rw [hsplit, hcomp, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun J _ => ?_
    split_ifs <;> simp
  -- per-subset lower bound
  set X : ℕ → ℝ := fun j => if j = k then N - a ^ k * T
    else -2 * a ^ j * N + (if j = 1 then a ^ (k - 1) / 2 * T else 0) with hX
  have hper : ∀ J : Finset (Fin k), (if Odd J.card then X J.card else 0) ≤
      (if Odd J.card then (-a) ^ J.card * A J + (-a) ^ (k - J.card) * A Jᶜ else 0) := by
    intro J
    by_cases hodd : Odd J.card
    · rw [if_pos hodd, if_pos hodd]
      have hJ : J.card ≤ k := card_le_fin J
      by_cases hk : J.card = k
      · have hJu : J = Finset.univ := by
          rw [← Finset.card_eq_iff_eq_univ, Fintype.card_fin]; exact hk
        subst hJu
        simp only [hX, hk, if_pos rfl, Finset.compl_univ, Nat.sub_self, pow_zero, one_mul, hU, h0,
          hkodd.neg_pow]
        linarith
      · have hlt : J.card < k := lt_of_le_of_ne hJ hk
        have hev : Even (k - J.card) := by
          rw [Nat.even_iff]; rw [Nat.odd_iff] at hodd; omega
        rw [hodd.neg_pow, hev.neg_pow]
        simp only [hX, if_neg hk]
        have hw : 0 ≤ a ^ J.card := pow_nonneg ha0 _
        have hv : 0 ≤ a ^ (k - J.card) := pow_nonneg ha0 _
        by_cases h1 : J.card = 1
        · rw [if_pos h1]
          rw [h1] at hv ⊢
          have hle : a ^ (k - 1) ≤ a ^ 1 :=
            pow_le_pow_of_le_one ha0 (by linarith) (by omega)
          have := pair89 (hS J) (hD J) hv hle
          linarith
        · rw [if_neg h1]
          by_cases hc : J.card ≤ k - J.card
          · have hle : a ^ (k - J.card) ≤ a ^ J.card :=
              pow_le_pow_of_le_one ha0 (by linarith) hc
            have := pair89 (hS J) (hD J) hv hle
            have h3 : 0 ≤ a ^ (k - J.card) / 2 * T := by positivity
            linarith
          · have hle : a ^ J.card ≤ a ^ (k - J.card) :=
              pow_le_pow_of_le_one ha0 (by linarith) (by omega)
            have := pair90 (hD J) (hA Jᶜ) hT0 hw hle
            linarith
    · rw [if_neg hodd, if_neg hodd]
  have hsum : ∑ J : Finset (Fin k), (if Odd J.card then X J.card else 0) =
      ∑ l ∈ Finset.range m, (k.choose (2 * l + 1) : ℝ) * X (2 * l + 1) + X k := by
    rw [sum_card (fun j => if Odd j then X j else 0)]
    rw [show k + 1 = 2 * (m + 1) by omega, sum_range_two_mul, Finset.sum_range_succ]
    have hev : ∀ l : ℕ, ¬ Odd (2 * l) := fun l => by rw [Nat.odd_iff]; omega
    have hod : ∀ l : ℕ, Odd (2 * l + 1) := fun l => ⟨l, rfl⟩
    simp only [hev, hod, if_false, if_true, mul_zero, zero_add]
    rw [show 2 * m + 1 = k by omega, Nat.choose_self]
    push_cast; ring
  have hXl : ∀ l ∈ Finset.range m, (k.choose (2 * l + 1) : ℝ) * X (2 * l + 1) =
      -2 * N * ((k.choose (2 * l + 1) : ℝ) * a ^ (2 * l + 1)) +
      (if l = 0 then (k : ℝ) * (a ^ (k - 1) / 2 * T) else 0) := by
    intro l hl
    have hl' := Finset.mem_range.mp hl
    have hne : 2 * l + 1 ≠ k := by omega
    simp only [hX, if_neg hne]
    by_cases h0' : l = 0
    · subst h0'
      simp [Nat.choose_one_right]
      ring
    · have : 2 * l + 1 ≠ 1 := by omega
      rw [if_neg this, if_neg h0']
      ring
  rw [Finset.sum_congr rfl hXl, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq' (Finset.range m) 0 (fun _ => (k : ℝ) * (a ^ (k - 1) / 2 * T)),
    if_pos (Finset.mem_range.mpr (by omega))] at hsum
  have hXk : X k = N - a ^ k * T := by simp [hX]
  rw [hXk] at hsum
  have hP : pPoly k a = 1 - 2 * ∑ l ∈ Finset.range m, (k.choose (2 * l + 1) : ℝ) * a ^ (2 * l + 1) := by
    unfold pPoly
    rw [if_pos hkodd, show k / 2 = m by omega]
  -- the trace coefficient is nonnegative
  have hTc : 0 ≤ (k : ℝ) * (a ^ (k - 1) / 2 * T) - a ^ k * T := by
    have hk1 : a ^ k = a * a ^ (k - 1) := by
      rw [← pow_succ']; congr 1; omega
    rw [hk1]
    have hkr : (2 : ℝ) ≤ k := by norm_cast; omega
    have hp : 0 ≤ a ^ (k - 1) * T := mul_nonneg (pow_nonneg ha0 _) hT0
    nlinarith
  have hfin := Finset.sum_le_sum (fun J (_ : J ∈ (Finset.univ : Finset (Finset (Fin k)))) => hper J)
  rw [hpair, hP]
  rw [hsum] at hfin
  nlinarith

end odd

section even

lemma comb_even (k m : ℕ) (hkdef : k = 2 * m) (hm : 1 ≤ m) (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2)
    (A : Finset (Fin k) → ℝ) (N T : ℝ)
    (hS : ∀ J, A J + A Jᶜ ≤ 2 * N + T / 2) (hD : ∀ J, A J - A Jᶜ ≤ 2 * N - T / 2)
    (hA : ∀ J, 0 ≤ A J) (h0 : A ∅ = N) (hU : A Finset.univ = T) (hT0 : 0 ≤ T)
    (hT2 : T ≤ 2 * N) :
    pPoly k a * N ≤ ∑ J : Finset (Fin k), (-a) ^ J.card * A J := by
  have hkev : ¬ Odd k := by rw [Nat.odd_iff]; omega
  have hkev' : Even k := ⟨m, by omega⟩
  have hsplit : ∑ J : Finset (Fin k), (-a) ^ J.card * A J =
      ∑ J : Finset (Fin k), (if Odd J.card then 0 else (-a) ^ J.card * A J) +
      ∑ J : Finset (Fin k), (if Odd J.card then (-a) ^ J.card * A J else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun J _ => ?_
    split_ifs <;> simp
  -- the even part
  have hE : N + a ^ k * T ≤
      ∑ J : Finset (Fin k), (if Odd J.card then 0 else (-a) ^ J.card * A J) := by
    have hne : (∅ : Finset (Fin k)) ≠ Finset.univ := by
      intro h
      have : (⟨0, by omega⟩ : Fin k) ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ _
      rw [← h] at this; simp at this
    have hsub := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun J : Finset (Fin k) => if Odd J.card then 0 else (-a) ^ J.card * A J)
      (Finset.subset_univ ({∅, Finset.univ} : Finset (Finset (Fin k))))
      (fun J _ _ => by
        by_cases h : Odd J.card
        · simp [h]
        · rw [if_neg h]
          have hev : Even J.card := Nat.not_odd_iff_even.mp h
          rw [hev.neg_pow]
          exact mul_nonneg (pow_nonneg ha0 _) (hA J))
    rw [Finset.sum_pair hne] at hsub
    simp only [Finset.card_empty, Finset.card_univ, Fintype.card_fin, hkev, if_false,
      Nat.not_odd_zero, pow_zero, one_mul, h0, hU, hkev'.neg_pow] at hsub
    linarith
  -- the odd part, paired with complements
  have hO2 : 2 * ∑ J : Finset (Fin k), (if Odd J.card then (-a) ^ J.card * A J else 0) =
      ∑ J : Finset (Fin k), (if Odd J.card then (-a) ^ J.card * A J + (-a) ^ (k - J.card) * A Jᶜ
        else 0) := by
    have hc : ∑ J : Finset (Fin k), (if Odd J.card then (-a) ^ J.card * A J else 0) =
        ∑ J : Finset (Fin k), (if Odd J.card then (-a) ^ (k - J.card) * A Jᶜ else 0) := by
      rw [← sum_compl_eq (fun J => if Odd J.card then (-a) ^ J.card * A J else 0)]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [card_compl_fin]
      have hJ : J.card ≤ k := card_le_fin J
      have hpar : Odd (k - J.card) ↔ Odd J.card := by
        rw [Nat.odd_iff, Nat.odd_iff]; omega
      by_cases h : Odd J.card
      · rw [if_pos (hpar.mpr h), if_pos h]
      · rw [if_neg (fun h' => h (hpar.mp h')), if_neg h]
    rw [two_mul]
    nth_rewrite 2 [hc]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun J _ => ?_
    split_ifs <;> simp
  set Y : ℕ → ℝ := fun j => 2 * a ^ (min j (k - j)) * N + a ^ (max j (k - j)) / 2 * T with hY
  have hper : ∀ J : Finset (Fin k), (if Odd J.card then -Y J.card else 0) ≤
      (if Odd J.card then (-a) ^ J.card * A J + (-a) ^ (k - J.card) * A Jᶜ else 0) := by
    intro J
    by_cases hodd : Odd J.card
    · rw [if_pos hodd, if_pos hodd]
      have hJ : J.card ≤ k := card_le_fin J
      have hodd2 : Odd (k - J.card) := by
        rw [Nat.odd_iff] at hodd ⊢; omega
      rw [hodd.neg_pow, hodd2.neg_pow]
      simp only [hY]
      by_cases hc : J.card ≤ k - J.card
      · rw [min_eq_left hc, max_eq_right hc]
        have hle : a ^ (k - J.card) ≤ a ^ J.card := pow_le_pow_of_le_one ha0 (by linarith) hc
        have := pair84 (hS J) (hD J) (pow_nonneg ha0 _) hle
        linarith
      · push Not at hc
        rw [min_eq_right hc.le, max_eq_left hc.le]
        have hle : a ^ J.card ≤ a ^ (k - J.card) :=
          pow_le_pow_of_le_one ha0 (by linarith) hc.le
        have hs' : A Jᶜ + A J ≤ 2 * N + T / 2 := by linarith [hS J]
        have hd' : A Jᶜ - A J ≤ 2 * N - T / 2 := by
          have := hD Jᶜ; rwa [compl_compl] at this
        have := pair84 hs' hd' (pow_nonneg ha0 _) hle
        linarith
    · rw [if_neg hodd, if_neg hodd]
  have hY_sum : ∑ J : Finset (Fin k), (if Odd J.card then -Y J.card else 0) =
      -(2 * ∑ j ∈ Finset.range m, (k.choose j : ℝ) * (if Odd j then
          2 * a ^ j * N + a ^ (k - j) / 2 * T else 0) +
        (k.choose m : ℝ) * (if Odd m then 2 * a ^ m * N + a ^ m / 2 * T else 0)) := by
    have h1 : ∑ J : Finset (Fin k), (if Odd J.card then -Y J.card else 0) =
        -∑ J : Finset (Fin k), (if Odd J.card then Y J.card else 0) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun J _ => ?_
      split_ifs <;> simp
    rw [h1, sum_card (fun j => if Odd j then Y j else 0), hkdef, sum_range_reflect_mid]
    congr 1
    have hmid : (2 * m).choose m * (if Odd m then Y m else 0) =
        ((2 * m).choose m : ℝ) * (if Odd m then 2 * a ^ m * N + a ^ m / 2 * T else 0) := by
      simp only [hY, hkdef, show 2 * m - m = m by omega, min_self, max_self]
    rw [hmid, add_left_inj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    have hpar : Odd (2 * m - j) ↔ Odd j := by rw [Nat.odd_iff, Nat.odd_iff]; omega
    rw [Nat.choose_symm (by omega : j ≤ 2 * m)]
    have hY1 : Y j = 2 * a ^ j * N + a ^ (2 * m - j) / 2 * T := by
      simp only [hY, hkdef, min_eq_left (by omega : j ≤ 2 * m - j),
        max_eq_right (by omega : j ≤ 2 * m - j)]
    have hY2 : Y (2 * m - j) = 2 * a ^ j * N + a ^ (2 * m - j) / 2 * T := by
      simp only [hY, hkdef, show 2 * m - (2 * m - j) = j by omega,
        min_eq_right (by omega : j ≤ 2 * m - j), max_eq_left (by omega : j ≤ 2 * m - j)]
    by_cases h : Odd j
    · rw [if_pos h, if_pos (hpar.mpr h), if_pos h, hY1, hY2]; ring
    · rw [if_neg h, if_neg (fun h' => h (hpar.mp h')), if_neg h]; ring
  -- sums S1, S2
  set S1 : ℝ := ∑ j ∈ Finset.range m, (if Odd j then (k.choose j : ℝ) * a ^ j else 0) with hS1
  set S2 : ℝ := ∑ j ∈ Finset.range m, (if Odd j then (k.choose j : ℝ) * a ^ (k - j) else 0)
    with hS2
  have hg : ∑ j ∈ Finset.range m, (k.choose j : ℝ) * (if Odd j then
      2 * a ^ j * N + a ^ (k - j) / 2 * T else 0) = 2 * N * S1 + T / 2 * S2 := by
    rw [hS1, hS2, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have hfilt : ∑ j ∈ (Finset.Ico 1 (k / 2)).filter Odd, (k.choose j : ℝ) * (2 * a ^ j + a ^ (k - j))
      = 2 * S1 + S2 := by
    rw [Finset.sum_filter, show k / 2 = m by omega, hS1, hS2, Finset.mul_sum,
      ← Finset.sum_add_distrib, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < m)]
    simp only [Nat.not_odd_zero, if_false, mul_zero, add_zero, zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> ring
  have hP : pPoly k a = 1 + 2 * a ^ k - (2 * S1 + S2) -
      (if Odd m then (3 / 2 : ℝ) * (k.choose m : ℝ) * a ^ m else 0) := by
    unfold pPoly
    rw [if_neg hkev, hfilt, show k / 2 = m by omega]
  have hS2n : 0 ≤ S2 := Finset.sum_nonneg fun j _ => by
    split_ifs
    · exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ha0 _)
    · exact le_refl _
  have hfin := Finset.sum_le_sum (fun J (_ : J ∈ (Finset.univ : Finset (Finset (Fin k)))) => hper J)
  rw [hY_sum, hg, ← hO2] at hfin
  rw [hsplit, hP]
  have hkr : (k : ℝ) = 2 * m := by rw [hkdef]; push_cast; ring
  by_cases hmo : Odd m
  · rw [if_pos hmo] at hfin ⊢
    -- κ_T = a^k - S2/2 - C(k,m) a^m / 4 ≤ 0
    have ham : a ^ m ≤ (k.choose m : ℝ) / 4 := by
      by_cases hm1 : m = 1
      · subst hm1
        rw [hkdef]; norm_num; linarith
      · have hc : 2 * m ≤ k.choose m := by
          have := Nat.choose_le_middle 1 k
          rw [Nat.choose_one_right, show k / 2 = m by omega] at this
          omega
        have hc' : (4 : ℝ) ≤ k.choose m := by
          have : 4 ≤ k.choose m := by omega
          exact_mod_cast this
        have : a ^ m ≤ 1 := pow_le_one₀ ha0 (by linarith)
        linarith
    have hak : a ^ k = a ^ m * a ^ m := by rw [← pow_add]; congr 1; omega
    have hamn : 0 ≤ a ^ m := pow_nonneg ha0 _
    have hκ : a ^ k - S2 / 2 - (k.choose m : ℝ) * a ^ m / 4 ≤ 0 := by
      rw [hak]; nlinarith
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hκ (by linarith : T - 2 * N ≤ 0)]
  · rw [if_neg hmo] at hfin ⊢
    have hm2 : 2 ≤ m := by
      rcases Nat.lt_or_ge m 2 with h | h
      · exfalso; apply hmo; rw [show m = 1 by omega]; exact odd_one
      · exact h
    have hS2k : (k.choose 1 : ℝ) * a ^ (k - 1) ≤ S2 := by
      have := Finset.single_le_sum (f := fun j => if Odd j then (k.choose j : ℝ) * a ^ (k - j) else 0)
        (s := Finset.range m) (fun j _ => by
          split_ifs
          · exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ha0 _)
          · exact le_refl _) (Finset.mem_range.mpr (by omega : 1 < m))
      simpa using this
    rw [Nat.choose_one_right] at hS2k
    have hak : a ^ k = a * a ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
    have hak1 : 0 ≤ a ^ (k - 1) := pow_nonneg ha0 _
    have hκ : a ^ k - S2 / 2 ≤ 0 := by
      rw [hak]
      have : (4 : ℝ) ≤ k := by rw [hkr]; norm_cast; omega
      nlinarith
    nlinarith [mul_nonneg_of_nonpos_of_nonpos hκ (by linarith : T - 2 * N ≤ 0)]

end even

theorem comb (k : ℕ) (hk : 2 ≤ k) (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2)
    (A : Finset (Fin k) → ℝ) (N T : ℝ)
    (hS : ∀ J, A J + A Jᶜ ≤ 2 * N + T / 2) (hD : ∀ J, A J - A Jᶜ ≤ 2 * N - T / 2)
    (hA : ∀ J, 0 ≤ A J) (h0 : A ∅ = N) (hU : A Finset.univ = T) (hT0 : 0 ≤ T)
    (hT2 : T ≤ 2 * N) :
    pPoly k a * N ≤ ∑ J : Finset (Fin k), (-a) ^ J.card * A J := by
  rcases Nat.even_or_odd' k with ⟨m, hm | hm⟩
  · exact comb_even k m hm (by omega) a ha0 ha1 A N T hS hD hA h0 hU hT0 hT2
  · exact comb_odd k m hm (by omega) a ha0 ha1 A N T hS hD hA h0 hU hT0

end T91



namespace T91B

lemma hn (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

section lag

variable {X : Type} [Fintype X]

lemma lagrange (p s : X → ℂ) :
    ∑ x, ∑ y, ‖p x * s y - p y * s x‖ ^ 2 =
      2 * ((∑ x, ‖p x‖ ^ 2) * (∑ x, ‖s x‖ ^ 2) - ‖∑ x, p x * star (s x)‖ ^ 2) := by
  apply Complex.ofReal_injective
  push_cast
  simp only [← Complex.ofReal_pow, hn]
  have key : ∀ x y, (p x * s y - p y * s x) * star (p x * s y - p y * s x) =
      (p x * star (p x)) * (s y * star (s y)) + (s x * star (s x)) * (p y * star (p y)) -
      (p x * star (s x)) * (s y * star (p y)) - (s x * star (p x)) * (p y * star (s y)) := by
    intro x y; simp only [star_sub, star_mul']; ring
  simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul_sum]
  have hst : ∑ x, s x * star (p x) = star (∑ x, p x * star (s x)) := by
    rw [star_sum]; refine Finset.sum_congr rfl fun x _ => ?_; rw [star_mul', star_star, mul_comm]
  rw [hst]
  have hst2 : ∑ x, p x * star (s x) = star (star (∑ x, p x * star (s x))) := by rw [star_star]
  ring

lemma cs2 (f g : X → X → ℂ) :
    ‖∑ x, ∑ y, f x y * star (g x y)‖ ^ 2 ≤
      (∑ x, ∑ y, ‖f x y‖ ^ 2) * (∑ x, ∑ y, ‖g x y‖ ^ 2) := by
  have h1 : ‖∑ x, ∑ y, f x y * star (g x y)‖ ≤ ∑ x, ∑ y, ‖f x y‖ * ‖g x y‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => (norm_sum_le _ _).trans
      (le_of_eq ?_))
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [norm_mul, norm_star]
  have h2 : (∑ x, ∑ y, ‖f x y‖ * ‖g x y‖) ^ 2 ≤
      (∑ x, ∑ y, ‖f x y‖ ^ 2) * (∑ x, ∑ y, ‖g x y‖ ^ 2) := by
    have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (X × X))
      (fun z => ‖f z.1 z.2‖) (fun z => ‖g z.1 z.2‖)
    simpa only [Fintype.sum_prod_type] using this
  have h0 : 0 ≤ ‖∑ x, ∑ y, f x y * star (g x y)‖ := norm_nonneg _
  calc _ ≤ (∑ x, ∑ y, ‖f x y‖ * ‖g x y‖) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ ≤ _ := h2

end lag

section decomp

variable {X : Type} [Fintype X] [DecidableEq X]

/-- A rank-at-most-two operator on a space of dimension at least two is `∑_r |e_r⟩⟨d_r|` with
`e_1, e_2` orthonormal. -/
lemma decomp2 (C : Matrix X X ℂ) (hC : C.rank ≤ 2) (hX : 2 ≤ Fintype.card X) :
    ∃ e d : Fin 2 → X → ℂ, (∀ r s, ∑ x, star (e r x) * e s x = if r = s then 1 else 0) ∧
      C = Matrix.of fun x y => ∑ r, e r x * star (d r y) := by
  have hA : (C * Cᴴ).IsHermitian := Matrix.isHermitian_mul_conjTranspose_self C
  set b := hA.eigenvectorBasis with hb
  set μ := hA.eigenvalues with hμ
  set u : X → X → ℂ := fun i => ⇑(b i) with hu
  set T := Finset.univ.filter (fun i => μ i ≠ 0) with hT
  have hTc : T.card ≤ 2 := by
    have : T.card = Fintype.card {i // μ i ≠ 0} := by rw [Fintype.card_subtype]
    rw [this, hμ, ← hA.rank_eq_card_non_zero_eigs, Matrix.rank_self_mul_conjTranspose]
    exact hC
  obtain ⟨F, hTF, hF2⟩ := Finset.exists_superset_card_eq hTc hX
  obtain ⟨t1, t2, hne, hFeq⟩ := Finset.card_eq_two.mp hF2
  have horth : ∀ i j, ∑ x, star (u i x) * u j x = if i = j then 1 else 0 := by
    intro i j
    have h := orthonormal_iff_ite.mp b.orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct] at h
    rw [← h, dotProduct]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [mul_comm]; rfl
  have hcomp : ∀ x z, ∑ i, u i x * star (u i z) = if x = z then 1 else 0 := by
    intro x z
    have hU : (hA.eigenvectorUnitary : Matrix X X ℂ) * star (hA.eigenvectorUnitary : Matrix X X ℂ) = 1 :=
      Unitary.mul_star_self_of_mem hA.eigenvectorUnitary.2
    have h := congrFun (congrFun hU x) z
    rw [Matrix.mul_apply, Matrix.one_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.star_apply, Matrix.IsHermitian.eigenvectorUnitary_apply,
      Matrix.IsHermitian.eigenvectorUnitary_apply]
  have hker : ∀ i, μ i = 0 → ∀ y, ∑ z, C z y * star (u i z) = 0 := by
    intro i hi y
    have hv : Cᴴ *ᵥ u i = 0 := by
      have hn : (star (Cᴴ *ᵥ u i) ⬝ᵥ (Cᴴ *ᵥ u i)) = 0 := by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.conjTranspose_conjTranspose,
          Matrix.mulVec_mulVec, hu]
        simp only
        rw [Matrix.IsHermitian.mulVec_eigenvectorBasis, ← hμ, hi, zero_smul, dotProduct_zero]
      exact dotProduct_star_self_eq_zero.mp (by rw [← hn]) |> fun h => by
        simpa using (dotProduct_self_star_eq_zero.mp (by rwa [dotProduct_comm] at hn))
    have := congrFun hv y
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.zero_apply] at this
    have h2 := congrArg star this
    rw [star_sum, star_zero] at h2
    rw [← h2]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [star_mul', star_star]
  refine ⟨![u t1, u t2], ![Cᴴ *ᵥ u t1, Cᴴ *ᵥ u t2], ?_, ?_⟩
  · intro r s
    fin_cases r <;> fin_cases s
    · show ∑ x, star (u t1 x) * u t1 x = _; rw [horth]; simp
    · show ∑ x, star (u t1 x) * u t2 x = _; rw [horth, if_neg hne]; simp
    · show ∑ x, star (u t2 x) * u t1 x = _; rw [horth, if_neg (Ne.symm hne)]; simp
    · show ∑ x, star (u t2 x) * u t2 x = _; rw [horth]; simp
  · ext x y
    have hstar : ∀ v : X → ℂ, star ((Cᴴ *ᵥ v) y) = ∑ z, C z y * star (v z) := by
      intro v
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul',
        star_star]
    simp only [Matrix.of_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hstar]
    have h1 : C x y = ∑ i, u i x * ∑ z, C z y * star (u i z) := by
      have : C x y = ∑ z, (∑ i, u i x * star (u i z)) * C z y := by
        simp only [hcomp]
        rw [Finset.sum_eq_single x (fun z _ hz => by rw [if_neg (Ne.symm hz), zero_mul])
          (fun h => absurd (Finset.mem_univ _) h)]
        rw [if_pos rfl, one_mul]
      rw [this]
      simp only [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun z _ => ?_
      ring
    rw [h1, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ F)]
    have h0 : ∑ i ∈ Finset.univ.filter (fun i => i ∉ F), u i x * ∑ z, C z y * star (u i z) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hiF : i ∉ F := (Finset.mem_filter.mp hi).2
      have hi' : μ i = 0 := by
        by_contra h
        exact hiF (hTF (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
      rw [hker i hi' y, mul_zero]
    rw [h0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter, hFeq, Finset.sum_pair hne]

lemma rank_one_form (C : Matrix X X ℂ) (hC : C.rank ≤ 1) :
    ∃ u w : X → ℂ, ∀ x y, C x y = u x * w y := by
  unfold Matrix.rank at hC
  obtain ⟨v, hv⟩ := finrank_le_one_iff.mp hC
  choose c hc using fun y : X =>
    hv ⟨C.mulVecLin (Pi.single y 1), LinearMap.mem_range_self _ _⟩
  refine ⟨fun x => (v : X → ℂ) x, c, fun x y => ?_⟩
  have h := congrArg (fun w : LinearMap.range C.mulVecLin => (w : X → ℂ) x) (hc y)
  simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVecLin_apply] at h
  rw [mul_comm, h]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

/-- A rank-at-most-two operator is `∑_r e_r d_r^*` with `⟨e_0, e_1⟩ = 0`. -/
lemma decomp (C : Matrix X X ℂ) (hC : C.rank ≤ 2) :
    ∃ e d : Fin 2 → X → ℂ, (∑ x, star (e 0 x) * e 1 x = 0) ∧
      ∀ x y, C x y = ∑ r, e r x * star (d r y) := by
  by_cases hX : 2 ≤ Fintype.card X
  · obtain ⟨e, d, he, hCe⟩ := decomp2 C hC hX
    refine ⟨e, d, ?_, fun x y => ?_⟩
    · have := he 0 1; simpa using this
    · rw [hCe]; rfl
  · have h1 : C.rank ≤ 1 := by
      have := Matrix.rank_le_card_width C; omega
    obtain ⟨u, w, huw⟩ := rank_one_form C h1
    refine ⟨![u, 0], ![fun y => star (w y), 0], ?_, fun x y => ?_⟩
    · simp
    · simp [Fin.sum_univ_two, huw]

end decomp


section bip

variable {U V : Type} [Fintype U] [Fintype V]

/-- `W(x,y) = p(y₁,x₂)s(x₁,y₂) − p(x₁,y₂)s(y₁,x₂)`, antisymmetric in `(x,y)`. -/
def W (p s : U × V → ℂ) (x y : U × V) : ℂ :=
  p (y.1, x.2) * s (x.1, y.2) - p (x.1, y.2) * s (y.1, x.2)

/-- The form `D(p,s,q,r) = ∑_{x,y} q(x) r(y) conj W(x,y)`. -/
noncomputable def Dform (p s q r : U × V → ℂ) : ℂ :=
  ∑ x, ∑ y, q x * r y * star (W p s x y)

lemma W_swap (p s : U × V → ℂ) (x y : U × V) : W p s y x = - W p s x y := by
  simp only [W]; ring

lemma W_sum (p s : U × V → ℂ) :
    ∑ x, ∑ y, ‖W p s x y‖ ^ 2 = ∑ x, ∑ y, ‖p x * s y - p y * s x‖ ^ 2 := by
  let φ : (U × V) × (U × V) → (U × V) × (U × V) := fun z => ((z.2.1, z.1.2), (z.1.1, z.2.2))
  have hφ : Function.Involutive φ := fun z => rfl
  rw [← Fintype.sum_prod_type' (fun x y => ‖W p s x y‖ ^ 2),
    ← Fintype.sum_prod_type' (fun x y => ‖p x * s y - p y * s x‖ ^ 2)]
  exact Fintype.sum_equiv (Function.Involutive.toPerm φ hφ) _ _ (fun z => rfl)

lemma D_bound (p s q r : U × V → ℂ) :
    ‖Dform p s q r‖ ^ 2 ≤
      ((∑ x, ‖p x‖ ^ 2) * (∑ x, ‖s x‖ ^ 2) - ‖∑ x, p x * star (s x)‖ ^ 2) *
      ((∑ x, ‖q x‖ ^ 2) * (∑ x, ‖r x‖ ^ 2) - ‖∑ x, q x * star (r x)‖ ^ 2) := by
  have hswap : Dform p s q r = - ∑ x, ∑ y, q y * r x * star (W p s x y) := by
    unfold Dform
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [W_swap, star_neg]; ring
  have h2D : 2 * Dform p s q r = ∑ x, ∑ y, (q x * r y - q y * r x) * star (W p s x y) := by
    have : 2 * Dform p s q r = Dform p s q r - ∑ x, ∑ y, q y * r x * star (W p s x y) := by
      linear_combination hswap
    rw [this]
    unfold Dform
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring
  have hcs := cs2 (fun x y => q x * r y - q y * r x) (W p s)
  rw [← h2D, W_sum, lagrange, lagrange] at hcs
  have h4 : ‖2 * Dform p s q r‖ ^ 2 = 4 * ‖Dform p s q r‖ ^ 2 := by
    rw [norm_mul]; norm_num; ring
  rw [h4] at hcs
  nlinarith

lemma lag_nonneg (p s : U × V → ℂ) :
    0 ≤ (∑ x, ‖p x‖ ^ 2) * (∑ x, ‖s x‖ ^ 2) - ‖∑ x, p x * star (s x)‖ ^ 2 := by
  have h := lagrange p s
  have h0 : 0 ≤ ∑ x, ∑ y, ‖p x * s y - p y * s x‖ ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
  linarith

lemma perm_a {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (g : A → B → C → D → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, g a b c d = ∑ c, ∑ a, ∑ d, ∑ b, g a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, g a b c d = ∑ a, ∑ c, ∑ b, ∑ d, g a b c d :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, ∑ d, g a b c d := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, g a b c d :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm

lemma perm_b {A B C D : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (g : A → B → C → D → ℂ) :
    ∑ a, ∑ b, ∑ c, ∑ d, g a b c d = ∑ a, ∑ c, ∑ b, ∑ d, g a b c d :=
  Finset.sum_congr rfl fun a _ => Finset.sum_comm

lemma Q1_eq (v w x y : U × V → ℂ) :
    ∑ b, ∑ d, (∑ a, v (a, b) * star (w (a, d))) * star (∑ a, x (a, b) * star (y (a, d))) =
    ∑ i, ∑ al, ∑ j, ∑ be, v (i, al) * y (j, be) * star (x (j, al) * w (i, be)) := by
  have h1 : ∀ b d, (∑ a, v (a, b) * star (w (a, d))) * star (∑ a, x (a, b) * star (y (a, d))) =
      ∑ a, ∑ a', v (a, b) * star (w (a, d)) * star (x (a', b) * star (y (a', d))) := by
    intro b d
    rw [star_sum, Finset.sum_mul_sum]
  simp only [h1]
  rw [perm_a]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun al _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun be _ => ?_
  simp only [star_mul', star_star]; ring

lemma Q2_eq (v w x y : U × V → ℂ) :
    ∑ a, ∑ c, (∑ b, v (a, b) * star (w (c, b))) * star (∑ b, x (a, b) * star (y (c, b))) =
    ∑ i, ∑ al, ∑ j, ∑ be, v (i, al) * y (j, be) * star (x (i, be) * w (j, al)) := by
  have h1 : ∀ a c, (∑ b, v (a, b) * star (w (c, b))) * star (∑ b, x (a, b) * star (y (c, b))) =
      ∑ b, ∑ b', v (a, b) * star (w (c, b)) * star (x (a, b') * star (y (c, b'))) := by
    intro a c
    rw [star_sum, Finset.sum_mul_sum]
  simp only [h1]
  rw [perm_b]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun al _ =>
    Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun be _ => ?_
  simp only [star_mul', star_star]; ring

lemma D_eq (x w v y : U × V → ℂ) :
    Dform x w v y = ∑ i, ∑ al, ∑ j, ∑ be,
      (v (i, al) * y (j, be) * star (x (j, al) * w (i, be)) -
        v (i, al) * y (j, be) * star (x (i, be) * w (j, al))) := by
  unfold Dform W
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun al _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun be _ => ?_
  rw [star_sub]; ring

/-- The rank-one sesquilinear identity:
`⟨Tr_U(vw*), Tr_U(xy*)⟩ − ⟨Tr_V(vw*), Tr_V(xy*)⟩ = D(x, w, v, y)`. -/
lemma Q_rank_one (v w x y : U × V → ℂ) :
    (∑ b, ∑ d, (∑ a, v (a, b) * star (w (a, d))) * star (∑ a, x (a, b) * star (y (a, d)))) -
    (∑ a, ∑ c, (∑ b, v (a, b) * star (w (c, b))) * star (∑ b, x (a, b) * star (y (c, b)))) =
    Dform x w v y := by
  rw [Q1_eq, Q2_eq, D_eq]
  simp only [← Finset.sum_sub_distrib]

end bip

section diff

variable {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

lemma frobSq_nonneg' {m n : Type} [Fintype m] [Fintype n] (X : Matrix m n ℂ) : 0 ≤ frobSq X :=
  Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg _

/-- Costa Rico's difference inequality on rank at most two:
`|‖Tr_U C‖² − ‖Tr_V C‖²| ≤ 2‖C‖² − ½|Tr C|²`. -/
theorem diff_bound (C : Matrix (U × V) (U × V) ℂ) (hC : C.rank ≤ 2) :
    |frobSq (tr1 C) - frobSq (tr2 C)| ≤ 2 * frobSq C - 1 / 2 * ‖C.trace‖ ^ 2 := by
  obtain ⟨e, d, horth, hCe⟩ := decomp C hC
  set D : Fin 2 → Fin 2 → ℂ := fun r s => Dform (e s) (d r) (e r) (d s) with hD
  -- the difference of the two squared norms
  have htr1 : ∀ b dd, tr1 C b dd = (∑ a, e 0 (a, b) * star (d 0 (a, dd))) +
      ∑ a, e 1 (a, b) * star (d 1 (a, dd)) := by
    intro b dd
    simp only [tr1, hCe, Fin.sum_univ_two, Finset.sum_add_distrib]
  have htr2 : ∀ a c, tr2 C a c = (∑ b, e 0 (a, b) * star (d 0 (c, b))) +
      ∑ b, e 1 (a, b) * star (d 1 (c, b)) := by
    intro a c
    simp only [tr2, hCe, Fin.sum_univ_two, Finset.sum_add_distrib]
  have hdiff : ((frobSq (tr1 C) - frobSq (tr2 C) : ℝ) : ℂ) = D 0 0 + D 0 1 + D 1 0 + D 1 1 := by
    have hQ := fun r s => Q_rank_one (e r) (d r) (e s) (d s)
    simp only [hD]
    rw [← hQ 0 0, ← hQ 0 1, ← hQ 1 0, ← hQ 1 1]
    unfold frobSq
    push_cast
    simp only [← Complex.ofReal_pow, hn, htr1, htr2, star_add, mul_add, add_mul,
      Finset.sum_add_distrib]
    ring
  -- bounds on the four terms
  set n : (U × V → ℂ) → ℝ := fun f => ∑ x, ‖f x‖ ^ 2 with hnd
  set t : (U × V → ℂ) → (U × V → ℂ) → ℂ := fun f g => ∑ x, f x * star (g x) with htd
  have hnn : ∀ f, 0 ≤ n f := fun f => Finset.sum_nonneg fun x _ => sq_nonneg _
  have hdiag : ∀ r, ‖D r r‖ ≤ n (e r) * n (d r) - ‖t (e r) (d r)‖ ^ 2 := by
    intro r
    have hb := D_bound (e r) (d r) (e r) (d r)
    have hF := lag_nonneg (e r) (d r)
    have h0 := norm_nonneg (D r r)
    simp only [hD]
    simp only [hnd, htd]
    nlinarith
  have hoff : ∀ r s, r ≠ s → ‖D r s‖ ≤ (n (e r) * n (d r) + n (e s) * n (d s)) / 2 := by
    intro r s _
    have hb := D_bound (e s) (d r) (e r) (d s)
    have hF1 := lag_nonneg (e s) (d r)
    have hF2 := lag_nonneg (e r) (d s)
    have h1 : 0 ≤ ‖∑ x, e s x * star (d r x)‖ ^ 2 := sq_nonneg _
    have h2 : 0 ≤ ‖∑ x, e r x * star (d s x)‖ ^ 2 := sq_nonneg _
    have hP : ((∑ x, ‖e s x‖ ^ 2) * (∑ x, ‖d r x‖ ^ 2) - ‖∑ x, e s x * star (d r x)‖ ^ 2) *
        ((∑ x, ‖e r x‖ ^ 2) * (∑ x, ‖d s x‖ ^ 2) - ‖∑ x, e r x * star (d s x)‖ ^ 2) ≤
        ((∑ x, ‖e s x‖ ^ 2) * (∑ x, ‖d r x‖ ^ 2)) * ((∑ x, ‖e r x‖ ^ 2) * (∑ x, ‖d s x‖ ^ 2)) :=
      mul_le_mul (by linarith) (by linarith) hF2 (by linarith)
    have h0 := norm_nonneg (D r s)
    have hX0 := mul_nonneg (hnn (e r)) (hnn (d r))
    have hX1 := mul_nonneg (hnn (e s)) (hnn (d s))
    simp only [hD]
    simp only [hnd] at hX0 hX1 ⊢
    nlinarith [sq_nonneg ((∑ x, ‖e r x‖ ^ 2) * (∑ x, ‖d r x‖ ^ 2) -
      (∑ x, ‖e s x‖ ^ 2) * (∑ x, ‖d s x‖ ^ 2))]
  -- frobenius norm and trace of `C`
  have hfro : frobSq C = n (e 0) * n (d 0) + n (e 1) * n (d 1) := by
    apply Complex.ofReal_injective
    unfold frobSq
    simp only [hnd]
    push_cast
    simp only [← Complex.ofReal_pow, hn, hCe, Fin.sum_univ_two]
    have hexp : ∀ x y, (e 0 x * star (d 0 y) + e 1 x * star (d 1 y)) *
        star (e 0 x * star (d 0 y) + e 1 x * star (d 1 y)) =
        (e 0 x * star (e 0 x)) * (d 0 y * star (d 0 y)) +
        (e 0 x * star (e 1 x)) * (star (d 0 y) * d 1 y) +
        (e 1 x * star (e 0 x)) * (star (d 1 y) * d 0 y) +
        (e 1 x * star (e 1 x)) * (d 1 y * star (d 1 y)) := by
      intro x y; simp only [star_add, star_mul', star_star]; ring
    simp only [hexp, Finset.sum_add_distrib, ← Finset.sum_mul_sum]
    have ho1 : ∑ x, e 0 x * star (e 1 x) = 0 := by
      have : ∑ x, e 0 x * star (e 1 x) = star (∑ x, star (e 0 x) * e 1 x) := by
        rw [star_sum]; refine Finset.sum_congr rfl fun x _ => ?_
        rw [star_mul', star_star, mul_comm]
      rw [this, horth, star_zero]
    have ho2 : ∑ x, e 1 x * star (e 0 x) = 0 := by
      rw [← horth]; refine Finset.sum_congr rfl fun x _ => ?_; rw [mul_comm]
    rw [ho1, ho2]; ring
  have htrace : C.trace = t (e 0) (d 0) + t (e 1) (d 1) := by
    simp only [Matrix.trace, Matrix.diag, hCe, Fin.sum_univ_two, Finset.sum_add_distrib, htd]
  -- assemble
  have habs : |frobSq (tr1 C) - frobSq (tr2 C)| = ‖((frobSq (tr1 C) - frobSq (tr2 C) : ℝ) : ℂ)‖ :=
    (Complex.norm_real _).symm
  rw [habs, hdiff, hfro, htrace]
  have hsum : ‖D 0 0 + D 0 1 + D 1 0 + D 1 1‖ ≤ ‖D 0 0‖ + ‖D 0 1‖ + ‖D 1 0‖ + ‖D 1 1‖ := by
    have := norm_add_le (D 0 0 + D 0 1 + D 1 0) (D 1 1)
    have := norm_add_le (D 0 0 + D 0 1) (D 1 0)
    have := norm_add_le (D 0 0) (D 0 1)
    linarith
  have h00 := hdiag 0
  have h11 := hdiag 1
  have h01 := hoff 0 1 (by decide)
  have h10 := hoff 1 0 (by decide)
  have htt := norm_add_le (t (e 0) (d 0)) (t (e 1) (d 1))
  have hn0 := norm_nonneg (t (e 0) (d 0))
  have hn1 := norm_nonneg (t (e 1) (d 1))
  have hs0 := norm_nonneg (t (e 0) (d 0) + t (e 1) (d 1))
  have hsq : ‖t (e 0) (d 0) + t (e 1) (d 1)‖ ^ 2 ≤ (‖t (e 0) (d 0)‖ + ‖t (e 1) (d 1)‖) ^ 2 :=
    pow_le_pow_left₀ hs0 htt 2
  nlinarith [sq_nonneg (‖t (e 0) (d 0)‖ - ‖t (e 1) (d 1)‖)]

end diff

end T91B

namespace T91B

section tb

variable {X : Type} [Fintype X] [DecidableEq X]

lemma lag_nonneg_X (p s : X → ℂ) :
    ‖∑ x, p x * star (s x)‖ ^ 2 ≤ (∑ x, ‖p x‖ ^ 2) * (∑ x, ‖s x‖ ^ 2) := by
  have h := lagrange p s
  have h0 : 0 ≤ ∑ x, ∑ y, ‖p x * s y - p y * s x‖ ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
  linarith

/-- `|Tr C|² ≤ 2‖C‖²` for `rank C ≤ 2` (Eq. (18)). -/
lemma trace_bound (C : Matrix X X ℂ) (hC : C.rank ≤ 2) : ‖C.trace‖ ^ 2 ≤ 2 * frobSq C := by
  obtain ⟨e, d, horth, hCe⟩ := decomp C hC
  have hfro : frobSq C = (∑ x, ‖e 0 x‖ ^ 2) * (∑ x, ‖d 0 x‖ ^ 2) +
      (∑ x, ‖e 1 x‖ ^ 2) * (∑ x, ‖d 1 x‖ ^ 2) := by
    apply Complex.ofReal_injective
    unfold frobSq
    push_cast
    simp only [← Complex.ofReal_pow, hn, hCe, Fin.sum_univ_two]
    have hexp : ∀ x y, (e 0 x * star (d 0 y) + e 1 x * star (d 1 y)) *
        star (e 0 x * star (d 0 y) + e 1 x * star (d 1 y)) =
        (e 0 x * star (e 0 x)) * (d 0 y * star (d 0 y)) +
        (e 0 x * star (e 1 x)) * (star (d 0 y) * d 1 y) +
        (e 1 x * star (e 0 x)) * (star (d 1 y) * d 0 y) +
        (e 1 x * star (e 1 x)) * (d 1 y * star (d 1 y)) := by
      intro x y; simp only [star_add, star_mul', star_star]; ring
    simp only [hexp, Finset.sum_add_distrib, ← Finset.sum_mul_sum]
    have ho1 : ∑ x, e 0 x * star (e 1 x) = 0 := by
      have : ∑ x, e 0 x * star (e 1 x) = star (∑ x, star (e 0 x) * e 1 x) := by
        rw [star_sum]; refine Finset.sum_congr rfl fun x _ => ?_
        rw [star_mul', star_star, mul_comm]
      rw [this, horth, star_zero]
    have ho2 : ∑ x, e 1 x * star (e 0 x) = 0 := by
      rw [← horth]; refine Finset.sum_congr rfl fun x _ => ?_; rw [mul_comm]
    rw [ho1, ho2]; ring
  have htrace : C.trace = (∑ x, e 0 x * star (d 0 x)) + ∑ x, e 1 x * star (d 1 x) := by
    simp only [Matrix.trace, Matrix.diag, hCe, Fin.sum_univ_two, Finset.sum_add_distrib]
  rw [hfro, htrace]
  have h0 := lag_nonneg_X (e 0) (d 0)
  have h1 := lag_nonneg_X (e 1) (d 1)
  have htt := norm_add_le (∑ x, e 0 x * star (d 0 x)) (∑ x, e 1 x * star (d 1 x))
  have hs0 := norm_nonneg ((∑ x, e 0 x * star (d 0 x)) + ∑ x, e 1 x * star (d 1 x))
  have hn0 := norm_nonneg (∑ x, e 0 x * star (d 0 x))
  have hn1 := norm_nonneg (∑ x, e 1 x * star (d 1 x))
  have hsq := pow_le_pow_left₀ hs0 htt 2
  nlinarith [sq_nonneg (‖∑ x, e 0 x * star (d 0 x)‖ - ‖∑ x, e 1 x * star (d 1 x)‖)]

end tb

end T91B

namespace T91T

open T91B

variable {k : ℕ} {ι : Fin k → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]

/-- Take the copies in `J` from `a` and the others from `b`. -/
def mix (J : Finset (Fin k)) (a b : ∀ i, ι i) : ∀ i, ι i := fun i => if i ∈ J then a i else b i

lemma merge_mix (J : Finset (Fin k)) (z z' : ∀ i : {i // i ∈ J}, ι i) (x y : ∀ i : {i // i ∉ J}, ι i) :
    mix J (merge J z x) (merge J z' y) = merge J z y := by
  funext i
  by_cases h : i ∈ J <;> simp [mix, merge, h]

lemma merge_symm (J : Finset (Fin k)) (z : ∀ i : {i // i ∈ J}, ι i) (x : ∀ i : {i // i ∉ J}, ι i) :
    merge J z x = (Equiv.piEquivPiSubtypeProd (· ∈ J) ι).symm (z, x) := rfl

/-- The squared Hilbert–Schmidt norm of a partial trace as a sum over pairs of configurations. -/
lemma frobSq_ptrace (J : Finset (Fin k)) (C : Matrix (∀ i, ι i) (∀ i, ι i) ℂ) :
    ((frobSq (ptraceJ J C) : ℝ) : ℂ) =
      ∑ a, ∑ b, C a (mix J a b) * star (C (mix J b a) b) := by
  have hn : ∀ w : ℂ, ((‖w‖ ^ 2 : ℝ) : ℂ) = w * star w := by
    intro w
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  set e := Equiv.piEquivPiSubtypeProd (· ∈ J) ι with he
  set G : (∀ i : {i // i ∉ J}, ι i) → (∀ i : {i // i ∉ J}, ι i) → (∀ i : {i // i ∈ J}, ι i) →
      (∀ i : {i // i ∈ J}, ι i) → ℂ :=
    fun x y z z' => C (merge J z x) (merge J z y) * star (C (merge J z' x) (merge J z' y)) with hG
  have hL : ((frobSq (ptraceJ J C) : ℝ) : ℂ) = ∑ x, ∑ y, ∑ z, ∑ z', G x y z z' := by
    unfold frobSq ptraceJ
    simp only [Complex.ofReal_sum, hn, Matrix.of_apply, star_sum, Finset.sum_mul, Finset.mul_sum,
      hG]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_comm
  have hR : ∑ a, ∑ b, C a (mix J a b) * star (C (mix J b a) b) =
      ∑ z, ∑ x, ∑ z', ∑ y, G x y z z' := by
    rw [← Fintype.sum_equiv e.symm _ _ (fun _ => rfl)]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => ?_
    rw [← Fintype.sum_equiv e.symm _ _ (fun _ => rfl)]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z' _ => Finset.sum_congr rfl fun y _ => ?_
    rw [← merge_symm, ← merge_symm, merge_mix, merge_mix]
  rw [hL, hR]
  calc ∑ x, ∑ y, ∑ z, ∑ z', G x y z z' = ∑ x, ∑ z, ∑ y, ∑ z', G x y z z' :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ x, ∑ z, ∑ z', ∑ y, G x y z z' :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => Finset.sum_comm
    _ = ∑ z, ∑ x, ∑ z', ∑ y, G x y z z' := Finset.sum_comm

/-- The bipartite regrouping `H^k ≅ H_J ⊗ H_{J^c}`. -/
abbrev EJ (J : Finset (Fin k)) : (∀ i, ι i) ≃ (∀ i : {i // i ∈ J}, ι i) × (∀ i : {i // i ∉ J}, ι i) :=
  Equiv.piEquivPiSubtypeProd (· ∈ J) ι

lemma sum_merge (J : Finset (Fin k)) (g : (∀ i, ι i) → ℂ) :
    ∑ a, g a = ∑ u, ∑ v, g (merge J u v) := by
  rw [← Fintype.sum_prod_type' (fun u v => g (merge J u v))]
  exact (Fintype.sum_equiv (EJ J).symm _ _ (fun p => rfl)).symm

lemma mix_compl (J : Finset (Fin k)) (u u' : ∀ i : {i // i ∈ J}, ι i)
    (v v' : ∀ i : {i // i ∉ J}, ι i) : mix Jᶜ (merge J u v) (merge J u' v') = merge J u' v := by
  funext i
  by_cases h : i ∈ J <;> simp [mix, merge, h]

lemma tr1_eq (J : Finset (Fin k)) (C : Matrix (∀ i, ι i) (∀ i, ι i) ℂ) :
    tr1 (C.submatrix (EJ J).symm (EJ J).symm) = ptraceJ J C := rfl

lemma tr2_eq (J : Finset (Fin k)) (C : Matrix (∀ i, ι i) (∀ i, ι i) ℂ) :
    frobSq (tr2 (C.submatrix (EJ J).symm (EJ J).symm)) = frobSq (ptraceJ Jᶜ C) := by
  apply Complex.ofReal_injective
  rw [frobSq_ptrace Jᶜ C]
  unfold frobSq tr2
  push_cast
  simp only [← Complex.ofReal_pow, hn, Matrix.submatrix_apply]
  rw [sum_merge J]
  have hin : ∀ u v, ∑ b, C (merge J u v) (mix Jᶜ (merge J u v) b) *
      star (C (mix Jᶜ b (merge J u v)) b) =
      ∑ u', ∑ v', C (merge J u v) (merge J u' v) * star (C (merge J u v') (merge J u' v')) := by
    intro u v
    rw [sum_merge J]
    refine Finset.sum_congr rfl fun u' _ => Finset.sum_congr rfl fun v' _ => ?_
    rw [mix_compl, mix_compl]
  simp only [hin]
  have hl : ∀ u u', (∑ v, C ((EJ J).symm (u, v)) ((EJ J).symm (u', v))) *
      star (∑ v, C ((EJ J).symm (u, v)) ((EJ J).symm (u', v))) =
      ∑ v, ∑ v', C (merge J u v) (merge J u' v) * star (C (merge J u v') (merge J u' v')) := by
    intro u u'
    rw [star_sum, Finset.sum_mul_sum]
    rfl
  simp only [hl]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_comm

lemma frob_sub (J : Finset (Fin k)) (C : Matrix (∀ i, ι i) (∀ i, ι i) ℂ) :
    frobSq (C.submatrix (EJ J).symm (EJ J).symm) = frobSq C := by
  unfold frobSq
  simp only [Matrix.submatrix_apply]
  have h1 : ∀ p : (∀ i : {i // i ∈ J}, ι i) × (∀ i : {i // i ∉ J}, ι i),
      ∑ q, ‖C ((EJ J).symm p) ((EJ J).symm q)‖ ^ 2 = ∑ b, ‖C ((EJ J).symm p) b‖ ^ 2 :=
    fun p => Fintype.sum_equiv (EJ J).symm _ _ (fun _ => rfl)
  rw [Finset.sum_congr rfl fun p _ => h1 p]
  exact Fintype.sum_equiv (EJ J).symm (fun p => ∑ b, ‖C ((EJ J).symm p) b‖ ^ 2)
    (fun x => ∑ b, ‖C x b‖ ^ 2) (fun _ => rfl)

lemma trace_subm (J : Finset (Fin k)) (C : Matrix (∀ i, ι i) (∀ i, ι i) ℂ) :
    (C.submatrix (EJ J).symm (EJ J).symm).trace = C.trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
  exact Fintype.sum_equiv (EJ J).symm _ _ (fun _ => rfl)

lemma frob_empty (C : Matrix (∀ i, ι i) (∀ i, ι i) ℂ) :
    frobSq (ptraceJ (∅ : Finset (Fin k)) C) = frobSq C := by
  apply Complex.ofReal_injective
  rw [frobSq_ptrace]
  unfold frobSq
  push_cast
  simp only [← Complex.ofReal_pow, hn]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have h1 : mix (∅ : Finset (Fin k)) a b = b := by funext i; simp [mix]
  have h2 : mix (∅ : Finset (Fin k)) b a = a := by funext i; simp [mix]
  rw [h1, h2]

lemma frob_univ (C : Matrix (∀ i, ι i) (∀ i, ι i) ℂ) :
    frobSq (ptraceJ (Finset.univ : Finset (Fin k)) C) = ‖C.trace‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [frobSq_ptrace, hn]
  have hm : ∀ a b : ∀ i, ι i, mix (Finset.univ : Finset (Fin k)) a b = a := by
    intro a b; funext i; simp [mix]
  simp only [hm]
  rw [Matrix.trace, star_sum, Finset.sum_mul_sum]
  rfl

end T91T

open T91B T91T in
/-- **Theorem 9.1** (complement-pair lower bound). -/
theorem solution (k : ℕ) (hk : 2 ≤ k) {ι : Fin k → Type} [∀ i, Fintype (ι i)]
    [∀ i, DecidableEq (ι i)] (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1 / 2)
    (C : Matrix (∀ i, ι i) (∀ i, ι i) ℂ) (hC : C.rank ≤ 2) :
    pPoly k a * frobSq C ≤ qForm (-a) C := by
  unfold qForm
  have hsum : ∀ J : Finset (Fin k), frobSq (ptraceJ J C) + frobSq (ptraceJ Jᶜ C) ≤
      2 * frobSq C + ‖C.trace‖ ^ 2 / 2 := by
    intro J
    have hr : (C.submatrix (EJ J).symm (EJ J).symm).rank ≤ 2 := by
      rw [Matrix.rank_submatrix]; exact hC
    have h := (WernerNondistill.theorem_6_1 (U := ∀ i : {i // i ∈ J}, ι i)
      (V := ∀ i : {i // i ∉ J}, ι i)).1 _ hr
    rw [tr1_eq, tr2_eq, frob_sub, trace_subm] at h
    linarith
  have hdif : ∀ J : Finset (Fin k), frobSq (ptraceJ J C) - frobSq (ptraceJ Jᶜ C) ≤
      2 * frobSq C - ‖C.trace‖ ^ 2 / 2 := by
    intro J
    have hr : (C.submatrix (EJ J).symm (EJ J).symm).rank ≤ 2 := by
      rw [Matrix.rank_submatrix]; exact hC
    have h := diff_bound (C.submatrix (EJ J).symm (EJ J).symm) hr
    rw [tr1_eq, tr2_eq, frob_sub, trace_subm] at h
    have := le_abs_self (frobSq (ptraceJ J C) - frobSq (ptraceJ Jᶜ C))
    linarith
  exact T91.comb k hk a ha0 ha1 (fun J => frobSq (ptraceJ J C)) (frobSq C) (‖C.trace‖ ^ 2)
    hsum hdif (fun J => frobSq_nonneg' _) (frob_empty C) (frob_univ C) (sq_nonneg _)
    (trace_bound C hC)
