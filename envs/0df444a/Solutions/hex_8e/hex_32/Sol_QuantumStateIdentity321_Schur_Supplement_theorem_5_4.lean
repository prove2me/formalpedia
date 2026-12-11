-- Prove2me | solution 1 for QuantumStateIdentity321.Schur.Supplement.theorem_5_4
-- status  : ACCEPTED   (prove)
-- author  : @bhiaibogf
-- created : 2026-12-11T14:55:08.581967+00:00
-- url     : https://prove2.me/submissions/21e389ad-0e8a-4478-961f-39566a585ccd

import Definitions.hex_d3.hex_2a.Def_QuantumStateIdentity321_Schur_Supplement_LowerBound
import Mathlib.Data.Nat.Choose.Sum

open QuantumStateIdentity321.Schur.Supplement
open scoped BigOperators

private theorem binomial_sum (m : ℕ) (a b : ℝ) :
    (∑ k : Fin (m + 1), (m.choose k.val : ℝ) * a ^ k.val * b ^ (m - k.val)) =
      (a + b) ^ m := by
  rw [add_pow, Fin.sum_univ_eq_sum_range
    (fun k => (m.choose k : ℝ) * a ^ k * b ^ (m - k))]
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem binom_total (m : ℕ) (p : ℝ) :
    ∑ k, binomPMF m p k = 1 := by
  unfold binomPMF
  rw [binomial_sum, add_sub_cancel, one_pow]

private theorem binom_pos {m : ℕ} {p : ℝ} (hp : 0 < p) (hq : p < 1)
    (k : Fin (m + 1)) : 0 < binomPMF m p k := by
  unfold binomPMF
  have hc : 0 < m.choose k.val := Nat.choose_pos (Nat.le_of_lt_succ k.isLt)
  have hq' : 0 < 1 - p := sub_pos.mpr hq
  positivity

private theorem binom_second (m : ℕ) (p : ℝ) (hp : 0 < p) (hq : p < 1) :
    (∑ k, binomPMF m (1 - p) k ^ 2 / binomPMF m p k) =
      ((3 * p ^ 2 - 3 * p + 1) / (p * (1 - p))) ^ m := by
  calc
    _ = ∑ k : Fin (m + 1), (m.choose k.val : ℝ) * ((1 - p) ^ 2 / p) ^ k.val *
        (p ^ 2 / (1 - p)) ^ (m - k.val) := by
      apply Finset.sum_congr rfl
      intro k _
      have hc : (m.choose k.val : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (Nat.le_of_lt_succ k.isLt)).ne'
      simp only [binomPMF, sub_sub_cancel, mul_pow, div_pow]
      field_simp [hc, hp.ne', (sub_pos.mpr hq).ne']
      simp only [← pow_mul]
      ring
    _ = _ := by
      rw [binomial_sum]
      congr 1
      field_simp [hp.ne', (sub_pos.mpr hq).ne']
      ring

private theorem product_sum {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] (f : ι → X → ℝ) :
    ∑ x : ι → X, ∏ i, f i (x i) = ∏ i, ∑ a, f i a := by
  classical
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

private theorem centered_moment {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X]
    (w r : X → ℝ) (hw : ∑ a, w a = 1) (hr : ∑ a, w a * r a = 0) (i j : ι) :
    (∑ x : ι → X, (∏ k, w (x k)) * (r (x i) * r (x j))) =
      if i = j then ∑ a, w a * r a ^ 2 else 0 := by
  classical
  let factor (k : ι) (a : X) := w a * ((if k = i then r a else 1) *
    (if k = j then r a else 1))
  have hfactor (x : ι → X) : (∏ k, w (x k)) * (r (x i) * r (x j)) =
      ∏ k, factor k (x k) := by
    simp only [factor, Finset.prod_mul_distrib]
    congr 1
    congr 1
    · rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ i)]
      · simp
      · intro k _ hk
        simp [hk]
    · rw [Finset.prod_eq_single_of_mem j (Finset.mem_univ j)]
      · simp
      · intro k _ hk
        simp [hk]
  simp_rw [hfactor]
  rw [product_sum]
  by_cases hij : i = j
  · subst j
    rw [if_pos rfl, Finset.prod_eq_single_of_mem i (Finset.mem_univ i)]
    · simp [factor, pow_two]
    · intro k _ hk
      simp [factor, hk, hw]
  · rw [if_neg hij]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [factor, hij] using hr)

private theorem replaced_eq_ratio (n m : ℕ) (p : ℝ) (hp : 0 < p) (hq : p < 1)
    (i : Fin n) (x : Fin n → Fin (m + 1)) :
    replacedLaw n m p i x = yesLaw n m p x *
      (binomPMF m (1 - p) (x i) / binomPMF m p (x i)) := by
  unfold replacedLaw yesLaw
  calc
    _ = ∏ j : Fin n, binomPMF m p (x j) *
        (if j = i then binomPMF m (1 - p) (x j) / binomPMF m p (x j) else 1) := by
      apply Finset.prod_congr rfl
      intro j _
      by_cases h : j = i
      · subst j
        simp only [ite_true]
        field_simp [(binom_pos hp hq (x i)).ne']
      · simp [h]
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_eq_single_of_mem i (Finset.mem_univ i)
        (f := fun j => if j = i then binomPMF m (1 - p) (x j) / binomPMF m p (x j)
          else 1)]
      · simp
      · intro j _ hj
        simp [hj]

private theorem weighted_abs_bound {X : Type} [Fintype X] (w z : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (ht : ∑ x, w x = 1) :
    (∑ x, w x * |z x|) ≤ Real.sqrt (∑ x, w x * z x ^ 2) := by
  have h := Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset X) hw
    (g := fun x => w x * z x ^ 2) (fun x => mul_nonneg (hw x) (sq_nonneg _))
  simp only [ht, Real.sqrt_one, one_mul, Real.sqrt_mul (hw _), Real.sqrt_sq_eq_abs,
    ← mul_assoc, Real.mul_self_sqrt (hw _)] at h
  exact h

theorem solution (n m : ℕ) (hn : 0 < n) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    tvDist (yesLaw n m p) (noLaw n m p) ≤
      Real.sqrt (1 / (4 * (n : ℝ)) *
        (((3 * p ^ 2 - 3 * p + 1) / (p * (1 - p))) ^ m - 1)) := by
  classical
  let w := binomPMF m p
  let v := binomPMF m (1 - p)
  let r (a : Fin (m + 1)) := v a / w a - 1
  let P := yesLaw n m p
  let Z (x : Fin n → Fin (m + 1)) := (n : ℝ)⁻¹ * ∑ i, r (x i)
  let B := ((3 * p ^ 2 - 3 * p + 1) / (p * (1 - p))) ^ m
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hw (a) : 0 < w a := binom_pos hp0 hp1 a
  have hP (x) : 0 ≤ P x := Finset.prod_nonneg fun _ _ => (hw _).le
  have htotal : ∑ x, P x = 1 := by
    change (∑ x : Fin n → Fin (m + 1), ∏ i, w (x i)) = 1
    rw [product_sum]
    simp [w, binom_total]
  have hr : ∑ a : Fin (m + 1), w a * r a = 0 := by
    have h (a : Fin (m + 1)) : w a * r a = v a - w a := by
      dsimp [r]
      field_simp [(hw a).ne']
    simp_rw [h]
    rw [Finset.sum_sub_distrib]
    simp [v, w, binom_total]
  have hr2 : ∑ a : Fin (m + 1), w a * r a ^ 2 = B - 1 := by
    have h (a : Fin (m + 1)) : w a * r a ^ 2 = v a ^ 2 / w a - 2 * v a + w a := by
      dsimp [r]
      field_simp [(hw a).ne']
      ring
    simp_rw [h]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    simp [v, w, B, binom_second m p hp0 hp1, binom_total]
    ring
  have hdiff (x) : noLaw n m p x - P x = P x * Z x := by
    unfold noLaw Z
    simp_rw [replaced_eq_ratio n m p hp0 hp1, ← Finset.mul_sum]
    change 1 / (n : ℝ) * (P x * ∑ i, v (x i) / w (x i)) - P x = _
    simp only [r, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp [hn']
  have hZ2 : ∑ x, P x * Z x ^ 2 = (n : ℝ)⁻¹ * (B - 1) := by
    calc
      _ = (n : ℝ)⁻¹ ^ 2 * ∑ x, ∑ i : Fin n, ∑ j : Fin n,
          P x * (r (x i) * r (x j)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        simp only [Z, pow_two]
        rw [mul_mul_mul_comm, Finset.sum_mul_sum]
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = (n : ℝ)⁻¹ ^ 2 * ∑ i : Fin n, ∑ j : Fin n,
          ∑ x, P x * (r (x i) * r (x j)) := by
        congr 1
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        exact Finset.sum_comm
      _ = _ := by
        have h (i j : Fin n) : (∑ x, P x * (r (x i) * r (x j))) =
            if i = j then B - 1 else 0 := by
          rw [← hr2]
          exact centered_moment w r (binom_total m p) hr i j
        simp_rw [h]
        simp [eq_comm, Finset.sum_const, nsmul_eq_mul]
        field_simp [hn']
  have htv : tvDist P (noLaw n m p) = (1 / 2) * ∑ x, P x * |Z x| := by
    unfold tvDist
    simp_rw [abs_sub_comm (P _) (noLaw n m p _), hdiff, abs_mul, abs_of_nonneg (hP _)]
  change tvDist P (noLaw n m p) ≤ Real.sqrt (1 / (4 * (n : ℝ)) * (B - 1))
  rw [htv]
  calc
    _ ≤ (1 / 2) * Real.sqrt (∑ x, P x * Z x ^ 2) :=
      mul_le_mul_of_nonneg_left (weighted_abs_bound P Z hP htotal) (by norm_num)
    _ = _ := by
      rw [hZ2, show 1 / (4 * (n : ℝ)) * (B - 1) =
        (1 / 4) * ((n : ℝ)⁻¹ * (B - 1)) by ring,
        Real.sqrt_mul (by norm_num : 0 ≤ (1 / 4 : ℝ))]
      norm_num [Real.sqrt_div]
