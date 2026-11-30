-- Prove2me | solution 1 for DerivativeChainPrivate.fejer_szego_cosine_moment_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @labuka
-- created : 2026-11-29T04:18:51.981702+00:00
-- url     : https://prove2.me/submissions/0186300c-eb8b-49e8-8bc3-e7dd8925b1fd

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic
open scoped BigOperators
set_option autoImplicit false

private lemma sin_recurrence (a : ℝ) (k : ℕ) :
    2 * Real.cos a * Real.sin (((k : ℝ) + 1) * a) =
      Real.sin ((k : ℝ) * a) + Real.sin (((k : ℝ) + 2) * a) := by
  have h1 := Real.sin_add (((k : ℝ) + 1) * a) a
  have h2 := Real.sin_sub (((k : ℝ) + 1) * a) a
  have h3 : ((k : ℝ) + 1) * a + a = ((k : ℝ) + 2) * a := by ring
  have h4 : ((k : ℝ) + 1) * a - a = (k : ℝ) * a := by ring
  rw [h3] at h1
  rw [h4] at h2
  linarith

private lemma cos_prod_nat (y : ℝ) (j : ℕ) (hj : 1 ≤ j) :
    2 * Real.cos y * Real.cos ((j : ℝ) * y) =
      Real.cos (((j + 1 : ℕ) : ℝ) * y) + Real.cos (((j - 1 : ℕ) : ℝ) * y) := by
  have h1 := Real.cos_add ((j : ℝ) * y) y
  have h2 := Real.cos_sub ((j : ℝ) * y) y
  have ha1 : (j : ℝ) * y + y = ((j + 1 : ℕ) : ℝ) * y := by push_cast; ring
  have ha2 : (j : ℝ) * y - y = ((j - 1 : ℕ) : ℝ) * y := by
    rw [Nat.cast_sub hj]; push_cast; ring
  rw [ha1] at h1
  rw [ha2] at h2
  linarith

private lemma fejer_szego_pointwise (d : ℕ) (hd : 1 ≤ d) (y : ℝ) :
    let a : ℝ := Real.pi / ((d : ℝ) + 1)
    let v : ℕ → ℝ := fun k => Real.sin (((k : ℝ) + 1) * a)
    (Real.cos y - Real.cos a) *
      ((∑ k ∈ Finset.range d, v k * Real.cos ((k : ℝ) * y)) ^ 2 +
       (∑ k ∈ Finset.range d, v k * Real.sin ((k : ℝ) * y)) ^ 2) =
    v (d - 1) * ∑ j ∈ Finset.Icc 1 d, v (d - j) * Real.cos ((j : ℝ) * y) := by
  intro a v
  have hq :
      (∑ k ∈ Finset.range d, v k * Real.cos ((k : ℝ) * y)) ^ 2 +
      (∑ k ∈ Finset.range d, v k * Real.sin ((k : ℝ) * y)) ^ 2 =
      ∑ k ∈ Finset.range d, ∑ l ∈ Finset.range d,
        v k * v l * Real.cos (((k : ℝ) - (l : ℝ)) * y) := by
    rw [sq, sq, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro k _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro l _
    have hsub : ((k : ℝ) - (l : ℝ)) * y = (k : ℝ) * y - (l : ℝ) * y := by ring
    rw [hsub, Real.cos_sub]; ring
  rw [hq]
  let c : ℕ → ℝ := fun j => ∑ k ∈ Finset.range (d - j), v k * v (k + j)
  have hq_cos :
      ∑ k ∈ Finset.range d, ∑ l ∈ Finset.range d,
        v k * v l * Real.cos (((k : ℝ) - (l : ℝ)) * y) =
      c 0 + 2 * ∑ j ∈ Finset.Icc 1 (d - 1), c j * Real.cos ((j : ℝ) * y) := by
    have hsplit : ∀ k ∈ Finset.range d,
        ∑ l ∈ Finset.range d, v k * v l * Real.cos (((k : ℝ) - (l : ℝ)) * y) =
          v k * v k +
          (∑ j ∈ Finset.Icc 1 (d - 1 - k), v k * v (k + j) * Real.cos ((j : ℝ) * y)) +
          (∑ j ∈ Finset.Icc 1 k, v (k - j) * v k * Real.cos ((j : ℝ) * y)) := by
      intro k hk
      have hkd : k < d := Finset.mem_range.mp hk
      have hpart : Finset.range d = insert k ((Finset.Ioo k d) ∪ (Finset.range k)) := by
        ext l; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Ioo]
        omega
      rw [hpart, Finset.sum_insert (by simp only [Finset.mem_union, Finset.mem_Ioo, Finset.mem_range]; omega)]
      have hdisj : Disjoint (Finset.Ioo k d) (Finset.range k) := by
        rw [Finset.disjoint_left]; intro l hl1 hl2
        simp only [Finset.mem_Ioo, Finset.mem_range] at hl1 hl2; omega
      rw [Finset.sum_union hdisj]
      have hdiag : v k * v k * Real.cos (((k : ℝ) - (k : ℝ)) * y) = v k * v k := by simp
      rw [hdiag, ← add_assoc]
      congr 1
      · congr 1
        refine Finset.sum_nbij' (fun l => l - k) (fun j => k + j) ?_ ?_ ?_ ?_ ?_
        · intro l hl; simp only [Finset.mem_Ioo] at hl; simp only [Finset.mem_Icc]; omega
        · intro j hj; simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_Ioo]; omega
        · intro l hl; simp only [Finset.mem_Ioo] at hl; omega
        · intro j _; omega
        · intro l hl; simp only [Finset.mem_Ioo] at hl
          have h1 : k + (l - k) = l := by omega
          have h2 : ((k : ℝ) - (l : ℝ)) * y = -(((l - k : ℕ) : ℝ) * y) := by
            rw [Nat.cast_sub hl.1.le]; ring
          rw [h1, h2, Real.cos_neg]
      · refine Finset.sum_nbij' (fun l => k - l) (fun j => k - j) ?_ ?_ ?_ ?_ ?_
        · intro l hl; simp only [Finset.mem_range] at hl; simp only [Finset.mem_Icc]; omega
        · intro j hj; simp only [Finset.mem_Icc] at hj; simp only [Finset.mem_range]; omega
        · intro l hl; simp only [Finset.mem_range] at hl; omega
        · intro j hj; simp only [Finset.mem_Icc] at hj; omega
        · intro l hl; simp only [Finset.mem_range] at hl
          have h1 : k - (k - l) = l := by omega
          have h2 : ((k : ℝ) - (l : ℝ)) * y = ((k - l : ℕ) : ℝ) * y := by
            rw [Nat.cast_sub hl.le]
          rw [h1, h2]; ring
    rw [Finset.sum_congr rfl hsplit]
    simp only [Finset.sum_add_distrib]
    have hdiag_sum : ∑ k ∈ Finset.range d, v k * v k = c 0 := by
      simp [c]
    have hup :
        ∑ k ∈ Finset.range d, ∑ j ∈ Finset.Icc 1 (d - 1 - k),
          v k * v (k + j) * Real.cos ((j : ℝ) * y) =
        ∑ j ∈ Finset.Icc 1 (d - 1), c j * Real.cos ((j : ℝ) * y) := by
      have hpad : ∀ k ∈ Finset.range d,
          ∑ j ∈ Finset.Icc 1 (d - 1 - k), v k * v (k + j) * Real.cos ((j : ℝ) * y) =
          ∑ j ∈ Finset.Icc 1 (d - 1),
            if k < d - j then v k * v (k + j) * Real.cos ((j : ℝ) * y) else 0 := by
        intro k hk
        rw [← Finset.sum_filter]
        congr 1; ext j; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
      rw [Finset.sum_congr rfl hpad, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j hj
      rw [← Finset.sum_filter, ← Finset.sum_mul]
      congr 1; dsimp [c]; congr 1; ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega
    have hdn :
        ∑ k ∈ Finset.range d, ∑ j ∈ Finset.Icc 1 k,
          v (k - j) * v k * Real.cos ((j : ℝ) * y) =
        ∑ j ∈ Finset.Icc 1 (d - 1), c j * Real.cos ((j : ℝ) * y) := by
      have hpad : ∀ k ∈ Finset.range d,
          ∑ j ∈ Finset.Icc 1 k, v (k - j) * v k * Real.cos ((j : ℝ) * y) =
          ∑ j ∈ Finset.Icc 1 (d - 1),
            if j ≤ k then v (k - j) * v k * Real.cos ((j : ℝ) * y) else 0 := by
        intro k hk
        have hkd : k < d := Finset.mem_range.mp hk
        rw [← Finset.sum_filter]
        congr 1; ext j; simp only [Finset.mem_Icc, Finset.mem_filter]; omega
      rw [Finset.sum_congr rfl hpad, Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j hj
      rw [← Finset.sum_filter, ← Finset.sum_mul]
      congr 1; dsimp [c]
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      refine Finset.sum_nbij' (fun k => k - j) (fun m => m + j) ?_ ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk; simp only [Finset.mem_range]; omega
      · intro m hm; simp only [Finset.mem_range] at hm; simp only [Finset.mem_filter, Finset.mem_range]; omega
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk; omega
      · intro m _; omega
      · intro k hk; simp only [Finset.mem_filter, Finset.mem_range] at hk
        have h1 : k - j + j = k := by omega
        rw [h1]
    rw [hdiag_sum, hup, hdn]; ring
  rw [hq_cos]
  have hvd : v d = 0 := by
    dsimp [v, a]
    have hpi : ((d : ℝ) + 1) * (Real.pi / ((d : ℝ) + 1)) = Real.pi := by
      have : (d : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rw [hpi, Real.sin_pi]
  have hc_rec_all : ∀ j : ℕ, 1 ≤ j → j ≤ d →
      c (j - 1) + c (j + 1) - 2 * Real.cos a * c j = v (d - j) * v (d - 1) := by
    intro j hj1 hjd
    have h2c : 2 * Real.cos a * c j =
        ∑ k ∈ Finset.range (d - j),
          (v k * Real.sin (((k + j : ℕ) : ℝ) * a) + v k * Real.sin ((((k + j : ℕ) : ℝ) + 2) * a)) := by
      dsimp [c]; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      have hr := sin_recurrence a (k + j)
      have hvk : v (k + j) = Real.sin ((((k + j : ℕ) : ℝ) + 1) * a) := rfl
      rw [hvk]
      linarith [congrArg (v k * ·) hr]
    rw [h2c, Finset.sum_add_distrib]
    have hfirst : ∑ k ∈ Finset.range (d - j), v k * Real.sin (((k + j : ℕ) : ℝ) * a) =
        c (j - 1) - v (d - j) * v (d - 1) := by
      have hterm : ∀ k ∈ Finset.range (d - j),
          v k * Real.sin (((k + j : ℕ) : ℝ) * a) = v k * v (k + (j - 1)) := by
        intro k _
        dsimp [v]
        congr 2
        have : ((k + (j - 1) : ℕ) : ℝ) + 1 = ((k + j : ℕ) : ℝ) := by
          have : k + (j - 1) + 1 = k + j := by omega
          exact_mod_cast this
        rw [this]
      rw [Finset.sum_congr rfl hterm]
      have hrange : d - (j - 1) = (d - j) + 1 := by omega
      dsimp [c]
      rw [hrange, Finset.sum_range_succ]
      have hlast : d - j + (j - 1) = d - 1 := by omega
      rw [hlast]; ring
    have hsecond : ∑ k ∈ Finset.range (d - j), v k * Real.sin ((((k + j : ℕ) : ℝ) + 2) * a) =
        c (j + 1) := by
      have hterm : ∀ k ∈ Finset.range (d - j),
          v k * Real.sin ((((k + j : ℕ) : ℝ) + 2) * a) = v k * v (k + (j + 1)) := by
        intro k _
        dsimp [v]; congr 2; push_cast; ring
      rw [Finset.sum_congr rfl hterm]
      by_cases hjeq : j = d
      · subst hjeq; simp [c]
      · have hrange : d - j = (d - (j + 1)) + 1 := by omega
        dsimp [c]
        rw [hrange, Finset.sum_range_succ]
        have hlast : d - (j + 1) + (j + 1) = d := by omega
        rw [hlast, hvd, mul_zero, add_zero]
    rw [hfirst, hsecond]; ring
  have hc1 : c 1 = Real.cos a * c 0 := by
    have h2c : 2 * Real.cos a * c 0 =
        ∑ k ∈ Finset.range d,
          (v k * Real.sin ((k : ℝ) * a) + v k * Real.sin (((k : ℝ) + 2) * a)) := by
      dsimp [c]; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      have hr := sin_recurrence a k
      dsimp [v] at hr ⊢
      linarith [congrArg (Real.sin (((k : ℝ) + 1) * a) * ·) hr]
    rw [Finset.sum_add_distrib] at h2c
    have h1 : ∑ k ∈ Finset.range d, v k * Real.sin ((k : ℝ) * a) = c 1 := by
      have hsplit : d = (d - 1) + 1 := by omega
      dsimp [c]
      conv_lhs => rw [hsplit]
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, Real.sin_zero, mul_zero, add_zero]
      apply Finset.sum_congr rfl; intro k _
      dsimp [v]
      have harg : (((k + 1 : ℕ) : ℝ) + 1) * a = ((k : ℝ) + 1 + 1) * a := by push_cast; ring
      have harg2 : (((k + 1 : ℕ) : ℝ)) * a = ((k : ℝ) + 1) * a := by push_cast; ring
      rw [harg, harg2]; ring
    have h2 : ∑ k ∈ Finset.range d, v k * Real.sin (((k : ℝ) + 2) * a) = c 1 := by
      have hsplit : d = (d - 1) + 1 := by omega
      dsimp [c]
      conv_lhs => rw [hsplit]
      rw [Finset.sum_range_succ]
      have hlast : Real.sin ((((d - 1 : ℕ) : ℝ) + 2) * a) = 0 := by
        have h1' : (((d - 1 : ℕ) : ℝ) + 2) = (d : ℝ) + 1 := by
          rw [Nat.cast_sub hd]; ring
        rw [h1']; exact hvd
      rw [hlast, mul_zero, add_zero]
      apply Finset.sum_congr rfl; intro k _
      dsimp [v]
      have harg : (((k + 1 : ℕ) : ℝ) + 1) * a = ((k : ℝ) + 2) * a := by push_cast; ring
      rw [harg]
    linarith
  have hcd : c d = 0 := by dsimp [c]; simp
  have hexp_lhs :
      (Real.cos y - Real.cos a) * (c 0 + 2 * ∑ j ∈ Finset.Icc 1 (d - 1), c j * Real.cos ((j : ℝ) * y)) =
      (c 1 - Real.cos a * c 0) +
      ∑ j ∈ Finset.Icc 1 d, (c (j - 1) + c (j + 1) - 2 * Real.cos a * c j) * Real.cos ((j : ℝ) * y) := by
    have hcos_sum :
        Real.cos y * (2 * ∑ j ∈ Finset.Icc 1 (d - 1), c j * Real.cos ((j : ℝ) * y)) =
        (∑ j ∈ Finset.Icc 1 (d - 1), c j * Real.cos (((j + 1 : ℕ) : ℝ) * y)) +
        (∑ j ∈ Finset.Icc 1 (d - 1), c j * Real.cos (((j - 1 : ℕ) : ℝ) * y)) := by
      rw [← mul_assoc, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro j hj
      have hp := cos_prod_nat y j (Finset.mem_Icc.mp hj).1
      linarith [congrArg (c j * ·) hp]
    have hshift_up :
        ∑ j ∈ Finset.Icc 1 (d - 1), c j * Real.cos (((j + 1 : ℕ) : ℝ) * y) =
        ∑ j ∈ Finset.Icc 2 d, c (j - 1) * Real.cos ((j : ℝ) * y) := by
      refine Finset.sum_nbij' (fun j => j + 1) (fun k => k - 1) ?_ ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
      · intro j _; omega
      · intro k hk; simp only [Finset.mem_Icc] at hk; omega
      · intro j _; simp
    have hshift_dn :
        ∑ j ∈ Finset.Icc 1 (d - 1), c j * Real.cos (((j - 1 : ℕ) : ℝ) * y) =
        c 1 + ∑ j ∈ Finset.Icc 1 (d - 2), c (j + 1) * Real.cos ((j : ℝ) * y) := by
      by_cases hd1 : d = 1
      · subst hd1
        have hc1_0 : c 1 = 0 := by simp [c]
        simp [hc1_0]
      · have hsplit : Finset.Icc 1 (d - 1) = insert 1 (Finset.Icc 2 (d - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hsplit, Finset.sum_insert (by simp)]
        simp only [Nat.sub_self, Nat.cast_zero, zero_mul, Real.cos_zero, mul_one]
        congr 1
        refine Finset.sum_nbij' (fun j => j - 1) (fun k => k + 1) ?_ ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_Icc] at hj ⊢; omega
        · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
        · intro j hj; simp only [Finset.mem_Icc] at hj; omega
        · intro k _; omega
        · intro j hj; simp only [Finset.mem_Icc] at hj
          have : j - 1 + 1 = j := by omega
          rw [this]
    have hrhs_split :
        ∑ j ∈ Finset.Icc 1 d, (c (j - 1) + c (j + 1) - 2 * Real.cos a * c j) * Real.cos ((j : ℝ) * y) =
        (∑ j ∈ Finset.Icc 1 d, c (j - 1) * Real.cos ((j : ℝ) * y)) +
        (∑ j ∈ Finset.Icc 1 d, c (j + 1) * Real.cos ((j : ℝ) * y)) -
        2 * Real.cos a * (∑ j ∈ Finset.Icc 1 d, c j * Real.cos ((j : ℝ) * y)) := by
      simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      congr 1; rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro j _; ring
    have hs1 : ∑ j ∈ Finset.Icc 1 d, c (j - 1) * Real.cos ((j : ℝ) * y) =
        c 0 * Real.cos y + ∑ j ∈ Finset.Icc 2 d, c (j - 1) * Real.cos ((j : ℝ) * y) := by
      have hsp : Finset.Icc 1 d = insert 1 (Finset.Icc 2 d) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsp, Finset.sum_insert (by simp)]; simp
    have hs2 : ∑ j ∈ Finset.Icc 1 d, c (j + 1) * Real.cos ((j : ℝ) * y) =
        ∑ j ∈ Finset.Icc 1 (d - 2), c (j + 1) * Real.cos ((j : ℝ) * y) := by
      symm
      apply Finset.sum_subset
      · intro x hx; simp only [Finset.mem_Icc] at hx ⊢; omega
      · intro x hx hnx; simp only [Finset.mem_Icc] at hx hnx
        have hcx : c (x + 1) = 0 := by
          have hz : d - (x + 1) = 0 := by omega
          simp [c, hz]
        rw [hcx, zero_mul]
    have hs3 : ∑ j ∈ Finset.Icc 1 d, c j * Real.cos ((j : ℝ) * y) =
        ∑ j ∈ Finset.Icc 1 (d - 1), c j * Real.cos ((j : ℝ) * y) := by
      have hsp : Finset.Icc 1 d = insert d (Finset.Icc 1 (d - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsp, Finset.sum_insert (by simp; omega), hcd, zero_mul, zero_add]
    rw [hrhs_split, hs1, hs2, hs3]
    have hmul_expand :
        (Real.cos y - Real.cos a) * (c 0 + 2 * ∑ j ∈ Finset.Icc 1 (d - 1), c j * Real.cos ((j : ℝ) * y)) =
        Real.cos y * c 0 - Real.cos a * c 0 +
        Real.cos y * (2 * ∑ j ∈ Finset.Icc 1 (d - 1), c j * Real.cos ((j : ℝ) * y)) -
        2 * Real.cos a * (∑ j ∈ Finset.Icc 1 (d - 1), c j * Real.cos ((j : ℝ) * y)) := by ring
    rw [hmul_expand, hcos_sum, hshift_up, hshift_dn]; ring
  rw [hexp_lhs, hc1, sub_self, zero_add, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j hj
  rcases Finset.mem_Icc.mp hj with ⟨hj1, hjd⟩
  rw [hc_rec_all j hj1 hjd]; ring

theorem solution (d N : ℕ) (hd : 1 ≤ d)
    (w x : Fin N → ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hx_lo : ∀ i, Real.pi / ((d : ℝ) + 1) ≤ x i)
    (hx_hi : ∀ i, x i ≤ Real.pi) :
    let a : ℝ := Real.pi / ((d : ℝ) + 1)
    ∑ j ∈ Finset.Icc 1 d,
      Real.sin ((((d - j : ℕ) : ℝ) + 1) * a) *
        (∑ i : Fin N, w i * Real.cos ((j : ℝ) * x i)) ≤ 0 := by
  intro a
  have ha_pos : 0 < a := div_pos Real.pi_pos (by positivity)
  have ha_lt_pi : a < Real.pi := by
    dsimp [a]
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) + 1)]
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    nlinarith [Real.pi_pos]
  have hvd_pos : 0 < Real.sin ((((d - 1 : ℕ) : ℝ) + 1) * a) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact mul_pos (by positivity) ha_pos
    · have h1 : (((d - 1 : ℕ) : ℝ) + 1) = (d : ℝ) := by
        rw [Nat.cast_sub hd]; ring
      rw [h1]; dsimp [a]
      rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < (d : ℝ) + 1)]
      nlinarith [Real.pi_pos]
  have hswap :
      ∑ j ∈ Finset.Icc 1 d,
        Real.sin ((((d - j : ℕ) : ℝ) + 1) * a) *
          (∑ i : Fin N, w i * Real.cos ((j : ℝ) * x i)) =
      ∑ i : Fin N, w i *
        (∑ j ∈ Finset.Icc 1 d,
          Real.sin ((((d - j : ℕ) : ℝ) + 1) * a) * Real.cos ((j : ℝ) * x i)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _; ring
  rw [hswap]
  apply Finset.sum_nonpos
  intro i _
  have hinner :
      ∑ j ∈ Finset.Icc 1 d,
        Real.sin ((((d - j : ℕ) : ℝ) + 1) * a) * Real.cos ((j : ℝ) * x i) ≤ 0 := by
    have hpt := fejer_szego_pointwise d hd (x i)
    dsimp only at hpt
    have hcos_le : Real.cos (x i) ≤ Real.cos a :=
      Real.strictAntiOn_cos.antitoneOn ⟨ha_pos.le, ha_lt_pi.le⟩
        ⟨ha_pos.le.trans (hx_lo i), hx_hi i⟩ (hx_lo i)
    have hq_nn : 0 ≤
        (∑ k ∈ Finset.range d, Real.sin (((k : ℝ) + 1) * a) * Real.cos ((k : ℝ) * x i)) ^ 2 +
        (∑ k ∈ Finset.range d, Real.sin (((k : ℝ) + 1) * a) * Real.sin ((k : ℝ) * x i)) ^ 2 :=
      add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hprod_le :
        Real.sin ((((d - 1 : ℕ) : ℝ) + 1) * a) *
          ∑ j ∈ Finset.Icc 1 d,
            Real.sin ((((d - j : ℕ) : ℝ) + 1) * a) * Real.cos ((j : ℝ) * x i) ≤ 0 := by
      have h1 : (Real.cos (x i) - Real.cos a) *
          ((∑ k ∈ Finset.range d, Real.sin (((k : ℝ) + 1) * a) * Real.cos ((k : ℝ) * x i)) ^ 2 +
           (∑ k ∈ Finset.range d, Real.sin (((k : ℝ) + 1) * a) * Real.sin ((k : ℝ) * x i)) ^ 2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hcos_le) hq_nn
      exact hpt.symm.trans_le h1
    exact nonpos_of_mul_nonpos_right hprod_le hvd_pos
  exact mul_nonpos_of_nonneg_of_nonpos (hw i) hinner

