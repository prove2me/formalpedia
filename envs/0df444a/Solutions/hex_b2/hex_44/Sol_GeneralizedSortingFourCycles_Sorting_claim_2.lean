-- Prove2me | solution 1 for GeneralizedSortingFourCycles.Sorting.claim_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T20:35:43.367803+00:00
-- url     : https://prove2.me/submissions/36f933d8-338b-4a99-a215-a0f830eeb4bb

import Mathlib
import Definitions.hex_b6.hex_f0.Def_GeneralizedSortingFourCycles_Sorting_DegreeBuckets

open scoped BigOperators
open Finset GeneralizedSortingFourCycles.Sorting

lemma gs2_amgm_small (x y l : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (hl : 0 < l) :
    y * x ^ 2 ≤ 2 / 3 * l * x ^ 3 + y ^ 3 / (3 * l ^ 2) := by
  rw [← sub_nonneg]
  have e : 2 / 3 * l * x ^ 3 + y ^ 3 / (3 * l ^ 2) - y * x ^ 2
      = (l * x - y) ^ 2 * (2 * l * x + y) / (3 * l ^ 2) := by
    field_simp; ring
  rw [e]; positivity

lemma gs2_amgm_large (x y m : ℝ) (hx : 0 ≤ x) (hy : 0 < y) (hm : 0 < m) :
    y * x ^ 2 ≤ 2 / 3 * m * (y ^ 3 * x ^ 3) + 1 / (3 * m ^ 2 * y ^ 3) := by
  rw [← sub_nonneg]
  have e : 2 / 3 * m * (y ^ 3 * x ^ 3) + 1 / (3 * m ^ 2 * y ^ 3) - y * x ^ 2
      = (m * y ^ 2 * x - 1) ^ 2 * (2 * (m * y ^ 2 * x) + 1) / (3 * m ^ 2 * y ^ 3) := by
    field_simp; ring
  rw [e]; positivity

lemma gs2_geoS (K : ℝ) (hK : 0 ≤ K) (L : ℕ) :
    ∑ i ∈ (range L).filter (fun i => (2:ℝ) ^ i ≤ K), (2:ℝ) ^ i ≤ 2 * K ∧
    ∑ i ∈ (range L).filter (fun i => (2:ℝ) ^ i ≤ K), (2:ℝ) ^ i ≤ 2 ^ L - 1 := by
  induction L with
  | zero => simp; linarith
  | succ L ih =>
    rw [range_add_one, filter_insert]
    split_ifs with h
    · rw [sum_insert (by simp)]
      constructor
      · linarith [ih.2]
      · rw [pow_succ]; linarith [ih.2]
    · refine ⟨ih.1, ?_⟩
      have : (0:ℝ) ≤ 2 ^ L := by positivity
      rw [pow_succ]; linarith [ih.2]

lemma gs2_geoT (K : ℝ) (hK : 0 < K) (L : ℕ) :
    ∑ i ∈ (range L).filter (fun i => ¬ (2:ℝ) ^ i ≤ K), 1 / (2:ℝ) ^ i ≤
      max 0 (2 / K - 2 / 2 ^ L) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [range_add_one, filter_insert]
    have h2 : (0:ℝ) < 2 ^ L := by positivity
    by_cases h : (2:ℝ) ^ L ≤ K
    · rw [if_neg (not_not.2 h)]
      refine le_trans ih (max_le_max le_rfl ?_)
      rw [pow_succ]
      have : 2 / ((2:ℝ) ^ L * 2) ≤ 2 / 2 ^ L :=
        div_le_div_of_nonneg_left (by norm_num) h2 (by linarith)
      linarith
    · rw [if_pos h, sum_insert (by simp)]
      push Not at h
      have hK' : 2 / (2:ℝ) ^ L ≤ 2 / K := div_le_div_of_nonneg_left (by norm_num) hK h.le
      have : max 0 (2 / K - 2 / 2 ^ L) = 2 / K - 2 / 2 ^ L := max_eq_right (by linarith)
      rw [this] at ih
      refine le_trans ?_ (le_max_right _ _)
      rw [pow_succ]
      have : 2 / ((2:ℝ) ^ L * 2) = 1 / 2 ^ L := by field_simp
      rw [this]
      have : 1 / (2:ℝ) ^ L = 2 / 2 ^ L - 1 / 2 ^ L := by ring
      linarith

lemma gs2_key (L : ℕ) (b : ℕ → ℝ) (hb : ∀ i, 0 ≤ b i) (P R : ℝ) (hP : 0 ≤ P) (hR : 0 ≤ R)
    (h1 : ∑ i ∈ range L, b i ≤ P ^ 3) (h2 : ∑ i ∈ range L, (2:ℝ) ^ i * b i ≤ 4 * R ^ 3) :
    ∑ i ∈ range L, ((2:ℝ) ^ i) ^ (1 / 3 : ℝ) * (b i) ^ (2 / 3 : ℝ) ≤ 4 * P * R := by
  -- degenerate cases: all buckets empty
  by_cases hPR : P = 0 ∨ R = 0
  · have hz : ∀ i ∈ range L, b i = 0 := by
      rcases hPR with h | h
      · rw [h] at h1
        have := (sum_eq_zero_iff_of_nonneg (fun i _ => hb i)).1
          (le_antisymm (by simpa using h1) (sum_nonneg fun i _ => hb i))
        exact this
      · rw [h] at h2
        intro i hi
        have hnn : ∀ j ∈ range L, 0 ≤ (2:ℝ) ^ j * b j := fun j _ =>
          mul_nonneg (pow_nonneg (by norm_num) j) (hb j)
        have := (sum_eq_zero_iff_of_nonneg hnn).1
          (le_antisymm (by simpa using h2) (sum_nonneg hnn)) i hi
        rcases mul_eq_zero.1 this with h | h
        · exact absurd h (pow_ne_zero _ (by norm_num))
        · exact h
    rw [sum_eq_zero (fun i hi => by rw [hz i hi, Real.zero_rpow (by norm_num), mul_zero])]
    positivity
  push Not at hPR
  have hP0 : 0 < P := lt_of_le_of_ne hP (Ne.symm hPR.1)
  have hR0 : 0 < R := lt_of_le_of_ne hR (Ne.symm hPR.2)
  set x : ℕ → ℝ := fun i => (b i) ^ (1 / 3 : ℝ) with hxdef
  set y : ℕ → ℝ := fun i => ((2:ℝ) ^ i) ^ (1 / 3 : ℝ) with hydef
  have hx0 : ∀ i, 0 ≤ x i := fun i => Real.rpow_nonneg (hb i) _
  have hy0 : ∀ i, 0 < y i := fun i => Real.rpow_pos_of_pos (by positivity) _
  have hx3 : ∀ i, x i ^ 3 = b i := fun i => by
    simp only [hxdef]; rw [← Real.rpow_natCast, ← Real.rpow_mul (hb i)]; norm_num
  have hy3 : ∀ i, y i ^ 3 = 2 ^ i := fun i => by
    simp only [hydef]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hterm : ∀ i, ((2:ℝ) ^ i) ^ (1 / 3 : ℝ) * (b i) ^ (2 / 3 : ℝ) = y i * x i ^ 2 := fun i => by
    simp only [hxdef, hydef]; rw [← Real.rpow_natCast (b i ^ _) 2, ← Real.rpow_mul (hb i)]; norm_num
  simp_rw [hterm]
  set K : ℝ := 4 * R ^ 3 / P ^ 3 with hK
  have hK0 : 0 < K := by positivity
  set l : ℝ := 2 * R / P ^ 2 with hl
  set m : ℝ := P / (2 * R ^ 2) with hm
  have hl0 : 0 < l := by positivity
  have hm0 : 0 < m := by positivity
  rw [← sum_filter_add_sum_filter_not (range L) (fun i => (2:ℝ) ^ i ≤ K)]
  set Ss := (range L).filter (fun i => (2:ℝ) ^ i ≤ K)
  set Sl := (range L).filter (fun i => ¬ (2:ℝ) ^ i ≤ K)
  have hs : ∑ i ∈ Ss, y i * x i ^ 2 ≤
      2 / 3 * l * (∑ i ∈ Ss, b i) + (∑ i ∈ Ss, (2:ℝ) ^ i) / (3 * l ^ 2) := by
    rw [mul_sum, sum_div, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have := gs2_amgm_small (x i) (y i) l (hx0 i) (hy0 i).le hl0
    rw [hx3, hy3] at this
    linarith
  have hL : ∑ i ∈ Sl, y i * x i ^ 2 ≤
      2 / 3 * m * (∑ i ∈ Sl, (2:ℝ) ^ i * b i) + (∑ i ∈ Sl, 1 / (2:ℝ) ^ i) / (3 * m ^ 2) := by
    rw [mul_sum, sum_div, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have := gs2_amgm_large (x i) (y i) m (hx0 i) (hy0 i) hm0
    rw [hx3, hy3] at this
    have e : 1 / (3 * m ^ 2 * (2:ℝ) ^ i) = 1 / 2 ^ i / (3 * m ^ 2) := by
      field_simp
    linarith
  have hA : ∑ i ∈ Ss, b i ≤ P ^ 3 :=
    le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ => hb i) h1
  have hB : ∑ i ∈ Sl, (2:ℝ) ^ i * b i ≤ 4 * R ^ 3 :=
    le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun i _ _ => mul_nonneg (by positivity) (hb i)) h2
  have hS : ∑ i ∈ Ss, (2:ℝ) ^ i ≤ 2 * K := (gs2_geoS K hK0.le L).1
  have hT : ∑ i ∈ Sl, 1 / (2:ℝ) ^ i ≤ 2 / K :=
    le_trans (gs2_geoT K hK0 L) (max_le (by positivity)
      (by have : (0:ℝ) ≤ 2 / 2 ^ L := by positivity
          linarith))
  have e : 2 / 3 * l * P ^ 3 + 2 * K / (3 * l ^ 2) + 2 / 3 * m * (4 * R ^ 3)
      + 2 / K / (3 * m ^ 2) = 4 * P * R := by
    simp only [hK, hl, hm]; field_simp; ring
  have i1 : 2 / 3 * l * (∑ i ∈ Ss, b i) ≤ 2 / 3 * l * P ^ 3 :=
    mul_le_mul_of_nonneg_left hA (by positivity)
  have i2 : (∑ i ∈ Ss, (2:ℝ) ^ i) / (3 * l ^ 2) ≤ 2 * K / (3 * l ^ 2) :=
    div_le_div_of_nonneg_right hS (by positivity)
  have i3 : 2 / 3 * m * (∑ i ∈ Sl, (2:ℝ) ^ i * b i) ≤ 2 / 3 * m * (4 * R ^ 3) :=
    mul_le_mul_of_nonneg_left hB (by positivity)
  have i4 : (∑ i ∈ Sl, 1 / (2:ℝ) ^ i) / (3 * m ^ 2) ≤ 2 / K / (3 * m ^ 2) :=
    div_le_div_of_nonneg_right hT (by positivity)
  linarith

lemma gs2_sum_deg {n : ℕ} (H : SimpleGraph (Fin n)) :
    ∑ v, entryDegree H v = 2 * activeEdgeCount H := by
  classical
  unfold entryDegree activeEdgeCount
  simp only [Finset.card_filter]
  rw [← Fintype.sum_prod_type' (f := fun v u => if H.Adj v u then 1 else 0)]
  have hsplit : ∀ p : Fin n × Fin n, (if H.Adj p.1 p.2 then 1 else 0) =
      (if p.1 < p.2 ∧ H.Adj p.1 p.2 then 1 else 0) +
      (if p.2 < p.1 ∧ H.Adj p.2 p.1 then 1 else 0) := by
    intro p
    by_cases h : H.Adj p.1 p.2
    · have h' := H.adj_symm h
      rcases lt_trichotomy p.1 p.2 with hl | hl | hl
      · simp [h, h', hl, hl.not_gt]
      · exact absurd (hl ▸ h) (H.loopless.irrefl _)
      · simp [h, h', hl, hl.not_gt]
    · have h' : ¬ H.Adj p.2 p.1 := fun h'' => h (H.adj_symm h'')
      simp [h, h']
  rw [Fintype.sum_congr _ _ hsplit, Finset.sum_add_distrib]
  rw [show (∑ p : Fin n × Fin n, if p.2 < p.1 ∧ H.Adj p.2 p.1 then 1 else 0) =
      ∑ p : Fin n × Fin n, if p.1 < p.2 ∧ H.Adj p.1 p.2 then 1 else 0 from
    Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun p => rfl)]
  ring

lemma gs2_mem {n : ℕ} (H : SimpleGraph (Fin n)) (i : ℕ) (v : Fin n) :
    v ∈ degreeBucket H i ↔
      (2:ℝ) ^ i / 2 < (entryDegree H v : ℝ) ∧ (entryDegree H v : ℝ) ≤ 2 ^ i := by
  unfold degreeBucket bucketUpper
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

lemma gs2_uniq {n : ℕ} (H : SimpleGraph (Fin n)) (L : ℕ) (v : Fin n) :
    ((range L).filter (fun i => v ∈ degreeBucket H i)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro i hi j hj
  simp only [Finset.mem_filter, gs2_mem] at hi hj
  have key : ∀ a b : ℕ, a < b → (2:ℝ) ^ b / 2 < entryDegree H v →
      (entryDegree H v : ℝ) ≤ 2 ^ a → False := by
    intro a b hab h1 h2
    have : (2:ℝ) ^ (a + 1) ≤ 2 ^ b := pow_le_pow_right₀ (by norm_num) hab
    rw [pow_succ] at this
    linarith
  rcases lt_trichotomy i j with h | h | h
  · exact (key i j h hj.2.1 hi.2.2).elim
  · exact h
  · exact (key j i h hi.2.1 hj.2.2).elim

lemma gs2_swap {n : ℕ} (H : SimpleGraph (Fin n)) (L : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ range L, f i * ((degreeBucket H i).card : ℝ) =
      ∑ v, ∑ i ∈ (range L).filter (fun i => v ∈ degreeBucket H i), f i := by
  classical
  have : ∀ i, f i * ((degreeBucket H i).card : ℝ) =
      ∑ v, if v ∈ degreeBucket H i then f i else 0 := by
    intro i
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  simp_rw [this]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_filter]

theorem solution (n : ℕ) (H : SimpleGraph (Fin n)) :
    (∑ i : Fin (bucketCount n),
      (bucketUpper i.val : ℝ) ^ (1 / 3 : ℝ) *
        ((degreeBucket H i.val).card : ℝ) ^ (2 / 3 : ℝ)) ≤
      4 * ((n : ℝ) * (activeEdgeCount H : ℝ)) ^ (1 / 3 : ℝ) := by
  classical
  rw [Fin.sum_univ_eq_sum_range (fun i => ((bucketUpper i : ℕ) : ℝ) ^ (1 / 3 : ℝ) *
    ((degreeBucket H i).card : ℝ) ^ (2 / 3 : ℝ))]
  simp only [bucketUpper, Nat.cast_pow, Nat.cast_ofNat]
  set L := bucketCount n
  set m : ℕ := activeEdgeCount H with hm
  have hn0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have hm0 : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have hP3 : ((n:ℝ) ^ (1 / 3 : ℝ)) ^ 3 = n := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0]; norm_num
  have hR3 : ((m:ℝ) ^ (1 / 3 : ℝ)) ^ 3 = m := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm0]; norm_num
  have h1 : ∑ i ∈ range L, ((degreeBucket H i).card : ℝ) ≤ ((n:ℝ) ^ (1 / 3 : ℝ)) ^ 3 := by
    rw [hP3]
    have := gs2_swap H L (fun _ => 1)
    simp only [one_mul] at this
    rw [this]
    calc ∑ v, ∑ i ∈ (range L).filter (fun i => v ∈ degreeBucket H i), (1:ℝ)
        ≤ ∑ _v : Fin n, (1:ℝ) := by
          refine Finset.sum_le_sum fun v _ => ?_
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast gs2_uniq H L v
      _ = n := by simp
  have h2 : ∑ i ∈ range L, (2:ℝ) ^ i * ((degreeBucket H i).card : ℝ) ≤
      4 * ((m:ℝ) ^ (1 / 3 : ℝ)) ^ 3 := by
    rw [hR3, gs2_swap H L (fun i => (2:ℝ) ^ i)]
    calc ∑ v, ∑ i ∈ (range L).filter (fun i => v ∈ degreeBucket H i), (2:ℝ) ^ i
        ≤ ∑ v, 2 * (entryDegree H v : ℝ) := by
          refine Finset.sum_le_sum fun v _ => ?_
          refine le_trans (Finset.sum_le_card_nsmul _ _ (2 * (entryDegree H v : ℝ)) ?_) ?_
          · intro i hi
            simp only [Finset.mem_filter, gs2_mem] at hi
            linarith [hi.2.1]
          · rw [nsmul_eq_mul]
            have := gs2_uniq H L v
            have hc : (((range L).filter (fun i => v ∈ degreeBucket H i)).card : ℝ) ≤ 1 := by
              exact_mod_cast this
            have : (0:ℝ) ≤ 2 * (entryDegree H v : ℝ) := by positivity
            nlinarith
      _ = 4 * (m : ℝ) := by
          rw [← Finset.mul_sum]
          have := gs2_sum_deg H
          have hc : (∑ v, (entryDegree H v : ℝ)) = 2 * (m : ℝ) := by
            rw [hm]; exact_mod_cast this
          rw [hc]; ring
  refine le_trans (gs2_key L _ (fun i => Nat.cast_nonneg _) _ _
    (Real.rpow_nonneg hn0 _) (Real.rpow_nonneg hm0 _) h1 h2) (le_of_eq ?_)
  rw [Real.mul_rpow hn0 hm0]; ring
