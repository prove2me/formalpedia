-- Prove2me | solution 1 for DisjointSubsys.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:03:51.744857+00:00
-- url     : https://prove2.me/submissions/ebe00984-58d3-4c5b-a7fa-75a798885b1a

import Mathlib
import Definitions.hex_13.hex_9a.Def_DisjointSubsys_Collision

noncomputable section

open DisjointSubsys

namespace L1Aux

/-- Ballot numbers `b_k(j) = k/(k+2j) · binom(k+2j, j)`, with `b_0(j) = [j = 0]`. -/
def bal (k j : ℕ) : ℝ :=
  if k = 0 then (if j = 0 then 1 else 0)
  else (k : ℝ) / (k + 2 * j) * (Nat.choose (k + 2 * j) j : ℝ)

lemma bal_zero_right (k : ℕ) : bal k 0 = 1 := by
  unfold bal
  by_cases h : k = 0
  · simp [h]
  · rw [if_neg h]
    have : (k : ℝ) ≠ 0 := by exact_mod_cast h
    simp [this]

lemma bal_zero_succ (j : ℕ) : bal 0 (j + 1) = 0 := by simp [bal]

lemma bal_succ (k j : ℕ) :
    bal (k + 1) j = ((k : ℝ) + 1) / (k + 1 + 2 * j) * (Nat.choose (k + 1 + 2 * j) j : ℝ) := by
  simp [bal]

/-- The closed form at `k`, also valid (as `0`) for `k = 0`, `j ≥ 1`. -/
lemma bal_closed (k j : ℕ) :
    bal k (j + 1) = (k : ℝ) / (k + 2 * (j + 1)) * (Nat.choose (k + 2 * (j + 1)) (j + 1) : ℝ) := by
  unfold bal
  by_cases h : k = 0
  · subst h; simp
  · rw [if_neg h]; push_cast; ring

/-- The ballot recursion `b_{k+1}(j+1) = b_k(j+1) + b_{k+2}(j)`. -/
lemma bal_rec (k j : ℕ) : bal (k + 1) (j + 1) = bal k (j + 1) + bal (k + 2) j := by
  rw [bal_succ, bal_closed, show k + 2 = (k + 1) + 1 by ring, bal_succ]
  -- `N = k + 2j + 2`, `n = N + 1`
  set N : ℕ := k + 2 * j + 2 with hN
  have e1 : k + 1 + 2 * (j + 1) = N + 1 := by omega
  have e2 : k + 2 * (j + 1) = N := by omega
  have e3 : k + 1 + 1 + 2 * j = N := by omega
  rw [e1, e2, e3]
  have h1 : (Nat.choose N (j + 1) : ℝ) * (N + 1) = (Nat.choose (N + 1) (j + 1) : ℝ) * (k + j + 2) := by
    have := Nat.choose_mul_succ_eq N (j + 1)
    have hsub : N + 1 - (j + 1) = k + j + 2 := by omega
    rw [hsub] at this
    exact_mod_cast this
  have h2 : ((N : ℝ) + 1) * (Nat.choose N j : ℝ) = (Nat.choose (N + 1) (j + 1) : ℝ) * (j + 1) := by
    have := Nat.add_one_mul_choose_eq N j
    exact_mod_cast this
  have hNR : (N : ℝ) = k + 2 * j + 2 := by rw [hN]; push_cast; ring
  have hN0 : (N : ℝ) ≠ 0 := by rw [hNR]; positivity
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  have e4 : ((k : ℝ) + 1 + 2 * ((j : ℝ) + 1)) = N + 1 := by rw [hNR]; ring
  have e5 : ((k : ℝ) + 2 * ((j : ℝ) + 1)) = N := by rw [hNR]; ring
  have e6 : ((k : ℝ) + 1 + 1 + 2 * (j : ℝ)) = N := by rw [hNR]; ring
  push_cast
  rw [e4, e5, e6]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div,
    div_eq_div_iff hN1 hN0]
  have key : ((k : ℝ) + 1) * (Nat.choose (N + 1) (j + 1) : ℝ) * N =
      ((k : ℝ) * (Nat.choose N (j + 1) : ℝ) + ((k : ℝ) + 1 + 1) * (Nat.choose N j : ℝ)) *
        (N + 1) := by
    linear_combination (-(k : ℝ)) * h1 - ((k : ℝ) + 2) * h2 +
      ((k : ℝ) + 1) * (Nat.choose (N + 1) (j + 1) : ℝ) * hNR
  linarith [key]

/-- Partial sums of the ballot generating function stay below `c^k` when `c = 1 + z c²`. -/
lemma partial_le (z c : ℝ) (hz : 0 ≤ z) (hc1 : 1 ≤ c) (hc : c = 1 + z * c ^ 2) :
    ∀ N k : ℕ, ∑ j ∈ Finset.range (N + 1), bal k j * z ^ j ≤ c ^ k := by
  intro N
  induction N with
  | zero =>
    intro k
    simp [bal_zero_right, one_le_pow₀ hc1]
  | succ N ih =>
    intro k
    induction k with
    | zero =>
      rw [Finset.sum_range_succ']
      have : ∑ j ∈ Finset.range (N + 1), bal 0 (j + 1) * z ^ (j + 1) = 0 := by
        apply Finset.sum_eq_zero; intro j _; rw [bal_zero_succ, zero_mul]
      rw [this, bal_zero_right]; simp
    | succ k ihk =>
      rw [Finset.sum_range_succ', bal_zero_right]
      simp_rw [bal_rec, add_mul]
      rw [Finset.sum_add_distrib]
      have hsplit : ∑ j ∈ Finset.range (N + 1), bal (k + 2) j * z ^ (j + 1) =
          z * ∑ j ∈ Finset.range (N + 1), bal (k + 2) j * z ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        ring
      have hk : ∑ j ∈ Finset.range (N + 1 + 1), bal k j * z ^ j =
          ∑ j ∈ Finset.range (N + 1), bal k (j + 1) * z ^ (j + 1) + 1 := by
        rw [Finset.sum_range_succ', bal_zero_right]; simp
      have h2 := ih (k + 2)
      have hz2 : z * ∑ j ∈ Finset.range (N + 1), bal (k + 2) j * z ^ j ≤ z * c ^ (k + 2) :=
        mul_le_mul_of_nonneg_left h2 hz
      have hck : c ^ (k + 1) = c ^ k + z * c ^ (k + 2) := by
        calc c ^ (k + 1) = c ^ k * c := pow_succ _ _
          _ = c ^ k * (1 + z * c ^ 2) := by rw [← hc]
          _ = c ^ k + z * c ^ (k + 2) := by ring
      rw [hsplit]
      linarith [ihk, hk]

end L1Aux

open L1Aux in
/-- **Lemma 1** (arXiv:2609.00126v1, p. 23, Eq. (3.6)). For a contiguous interval `I` of
`n_I ≥ 1` qudits of local dimension `q ≥ 2`, with `D_I = q^{n_I}` and `c_I(t')` of Eq. (3.4),
`Σ_{t'=1}^{t} c_I(t') (q/(q²+1))^{2t'} ≤ 1/D_I` for every depth `t ≥ 1`. -/
theorem solution (q nI t : ℕ) (hq : 2 ≤ q) (hnI : 1 ≤ nI) (ht : 1 ≤ t) :
    ∑ t' ∈ Finset.Icc 1 t, collisionCount nI t' * ((q : ℝ) / ((q : ℝ) ^ 2 + 1)) ^ (2 * t') ≤
      1 / (q : ℝ) ^ nI := by
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  set x : ℝ := (q : ℝ) / ((q : ℝ) ^ 2 + 1) with hx
  have hx0 : 0 ≤ x := by positivity
  have hrhs : 0 ≤ 1 / (q : ℝ) ^ nI := by positivity
  by_cases hev : nI % 2 = 0
  · set h := nI / 2 with hh
    have hnI2 : nI = 2 * h := by omega
    have hh1 : 1 ≤ h := by omega
    set z : ℝ := x ^ 2 with hz
    set c : ℝ := ((q : ℝ) ^ 2 + 1) / (q : ℝ) ^ 2 with hcdef
    have hz0 : 0 ≤ z := by positivity
    have hc1 : 1 ≤ c := by
      rw [hcdef, le_div_iff₀ (by positivity)]; linarith
    have hc : c = 1 + z * c ^ 2 := by
      rw [hcdef, hz, hx]
      field_simp
    have hxc : x * c = 1 / q := by
      rw [hx, hcdef]
      field_simp
    by_cases hth : h ≤ t
    · have hzero : ∀ t' ∈ Finset.Icc 1 t, t' ∉ Finset.Icc h t →
          collisionCount nI t' * x ^ (2 * t') = 0 := by
        intro t' ht' hn
        rw [Finset.mem_Icc] at ht' hn
        have : t' < h := by omega
        unfold collisionCount
        rw [if_neg (by omega), zero_mul]
      rw [← Finset.sum_subset (fun t' ht' => by
        rw [Finset.mem_Icc] at ht' ⊢; omega) hzero]
      rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range]
      have hterm : ∀ j : ℕ, collisionCount nI (h + j) * x ^ (2 * (h + j)) =
          x ^ (2 * h) * (L1Aux.bal (2 * h) j * z ^ j) := by
        intro j
        unfold collisionCount
        rw [if_pos (by omega)]
        have hsub : h + j - nI / 2 = j := by omega
        rw [hsub]
        unfold L1Aux.bal
        rw [if_neg (by omega)]
        have e1 : 2 * (h + j) = 2 * h + 2 * j := by ring
        rw [e1, hnI2, hz, ← pow_mul, pow_add]
        push_cast
        ring
      simp_rw [hterm]
      rw [← Finset.mul_sum]
      have hN : t + 1 - h = (t - h) + 1 := by omega
      rw [hN]
      have hp := L1Aux.partial_le z c hz0 hc1 hc (t - h) (2 * h)
      calc x ^ (2 * h) * ∑ j ∈ Finset.range (t - h + 1), L1Aux.bal (2 * h) j * z ^ j
          ≤ x ^ (2 * h) * c ^ (2 * h) := mul_le_mul_of_nonneg_left hp (by positivity)
        _ = (x * c) ^ (2 * h) := by rw [mul_pow]
        _ = 1 / (q : ℝ) ^ nI := by rw [hxc, hnI2, one_div_pow]
    · have : ∑ t' ∈ Finset.Icc 1 t, collisionCount nI t' * x ^ (2 * t') = 0 := by
        apply Finset.sum_eq_zero
        intro t' ht'
        rw [Finset.mem_Icc] at ht'
        unfold collisionCount
        rw [if_neg (by omega), zero_mul]
      rw [this]; exact hrhs
  · have : ∑ t' ∈ Finset.Icc 1 t, collisionCount nI t' * x ^ (2 * t') = 0 := by
      apply Finset.sum_eq_zero
      intro t' _
      unfold collisionCount
      rw [if_neg (by omega), zero_mul]
    rw [this]; exact hrhs
