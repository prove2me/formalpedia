-- Prove2me | solution 1 for MulticolourRamsey.lemma_A_1
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-11-30T13:07:02.184042+00:00
-- url     : https://prove2.me/submissions/b1454ebb-cfb4-4a26-990c-a669915fe810

import Mathlib
open scoped BigOperators

section -- RamseyCoefficientOnly


namespace MulticolourRamsey.Recurrence

open Finset

private lemma sum_decrement {r : ℕ} (h : Fin r → ℕ) (i : Fin r) (hi : 1 ≤ h i) :
    (∑ j, Function.update h i (h i - 1) j) + 1 = ∑ j, h j := by
  classical
  let h' := Function.update h i (h i - 1)
  have he : (∑ j ∈ (Finset.univ : Finset (Fin r)).erase i, h' j) =
      ∑ j ∈ (Finset.univ : Finset (Fin r)).erase i, h j := by
    apply Finset.sum_congr rfl
    intro j hj
    exact Function.update_of_ne (Finset.ne_of_mem_erase hj) _ h
  have h1 := Finset.sum_erase_add Finset.univ h' (Finset.mem_univ i)
  have h2 := Finset.sum_erase_add Finset.univ h (Finset.mem_univ i)
  rw [he] at h1
  have hh : h' i = h i - 1 := by simp [h']
  rw [hh] at h1
  change (∑ j, h' j) + 1 = _
  omega

private lemma factorial_step_of_pos (n : ℕ) (hn : 0 < n) :
    n.factorial = n * (n - 1).factorial := by
  calc
    n.factorial = ((n-1)+1).factorial := by rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
    _ = n * (n-1).factorial := by rw [Nat.factorial_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]

private lemma product_factorial_decrement {r : ℕ} (h : Fin r → ℕ)
    (i : Fin r) (hi : 0 < h i) :
    (∏ j, (h j).factorial) = h i * ∏ j, (Function.update h i (h i - 1) j).factorial := by
  classical
  let h' := Function.update h i (h i - 1)
  have hp : (∏ j ∈ (Finset.univ : Finset (Fin r)).erase i, (h' j).factorial) =
      ∏ j ∈ (Finset.univ : Finset (Fin r)).erase i, (h j).factorial := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [h', Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have h1 := Finset.prod_erase_mul Finset.univ (fun j => (h' j).factorial) (Finset.mem_univ i)
  have h2 := Finset.prod_erase_mul Finset.univ (fun j => (h j).factorial) (Finset.mem_univ i)
  have hh : h' i = h i - 1 := by simp [h']
  rw [hp, hh] at h1
  change (∏ j, (h j).factorial) = h i * ∏ j, (h' j).factorial
  rw [← h1, ← h2, factorial_step_of_pos _ hi]
  ring

private lemma coefficient_step_nat {r : ℕ} (h : Fin r → ℕ) (j : Fin r) (hj : 0 < h j) :
    (∑ i, h i) * Nat.multinomial Finset.univ (Function.update h j (h j - 1)) =
      h j * Nat.multinomial Finset.univ h := by
  let m := ∑ i, h i
  let P := ∏ i, (h i).factorial
  let h' := Function.update h j (h j - 1)
  have hP : 0 < P := Finset.prod_pos (fun i _ => Nat.factorial_pos (h i))
  have hm : 0 < m := hj.trans_le
    (Finset.single_le_sum (fun i _ => Nat.zero_le (h i)) (Finset.mem_univ j))
  have hd : ∑ i, h' i = m - 1 := by
    have hd0 := sum_decrement h j hj
    change (∑ i, h' i) + 1 = m at hd0
    omega
  have hnext : P * Nat.multinomial Finset.univ h' = h j * (m - 1).factorial := by
    change (∏ i, (h i).factorial) * Nat.multinomial Finset.univ h' = _
    rw [product_factorial_decrement h j hj, Nat.mul_assoc, Nat.multinomial_spec, hd]
  have hcur : P * Nat.multinomial Finset.univ h = m.factorial :=
    Nat.multinomial_spec _ _
  apply Nat.mul_left_cancel hP
  change P * (m * Nat.multinomial Finset.univ h') = P * (h j * Nat.multinomial Finset.univ h)
  rw [mul_left_comm P m, hnext, mul_left_comm m (h j), ← factorial_step_of_pos m hm,
      ← hcur, mul_left_comm (h j) P]

def shortenedTargets {r : ℕ} (k t : ℕ) (j : Fin r) : Fin r → ℕ :=
  Function.update (fun _ => k) j (k - t)

theorem sum_shortenedTargets {r : ℕ} (k t : ℕ) (j : Fin r) (htk : t ≤ k) :
    (∑ i, shortenedTargets k t j i) = r * k - t := by
  have heq : shortenedTargets k t j = fun i => k - (if i = j then t else 0) := by
    funext i
    by_cases hij : i = j
    · subst i
      simp [shortenedTargets]
    · simp [shortenedTargets, hij, Function.update_of_ne hij]
  rw [heq, Finset.sum_tsub_distrib Finset.univ (fun i _ => by split <;> omega)]
  simp

private lemma shortenedTargets_step {r : ℕ} (k t : ℕ) (j : Fin r) :
    Function.update (shortenedTargets k t j) j (shortenedTargets k t j j - 1) =
      shortenedTargets k (t + 1) j := by
  funext i
  by_cases hij : i = j
  · subst i
    simp [shortenedTargets]
    omega
  · simp [shortenedTargets, Function.update_of_ne hij]

private lemma coefficient_step_real {r : ℕ} (hr : 0 < r) (k t : ℕ) (htk : t < k) (j : Fin r) :
    (Nat.multinomial Finset.univ (shortenedTargets k (t+1) j) : ℝ) =
      (Nat.multinomial Finset.univ (shortenedTargets k t j) : ℝ) *
        (((k : ℝ) - t) / ((r : ℝ) * k - t)) := by
  have hpos : 0 < shortenedTargets k t j j := by
    simp [shortenedTargets]
    omega
  have hN := coefficient_step_nat (shortenedTargets k t j) j hpos
  rw [sum_shortenedTargets k t j htk.le, shortenedTargets_step] at hN
  have hJ : shortenedTargets k t j j = k - t := by simp [shortenedTargets]
  rw [hJ] at hN
  have htrk : t < r * k := htk.trans_le (Nat.le_mul_of_pos_left k hr)
  have hD : 0 < ((r : ℝ) * k - t) := by
    apply sub_pos.mpr
    exact_mod_cast htrk
  have hR := congrArg (fun x : ℕ => (x : ℝ)) hN
  push_cast [Nat.cast_sub htrk.le, Nat.cast_sub htk.le] at hR
  rw [← mul_div_assoc, eq_div_iff hD.ne']
  simpa [mul_comm] using hR

/-- Exact factorial ratio for shortening a single colour class. -/
theorem shortened_multinomial_eq_product {r : ℕ} (hr : 0 < r) (k t : ℕ) (htk : t ≤ k) (j : Fin r) :
    (Nat.multinomial Finset.univ (shortenedTargets k t j) : ℝ) =
      (Nat.multinomial (Finset.univ : Finset (Fin r)) (fun _ => k) : ℝ) *
        ∏ i ∈ Finset.range t, (((k : ℝ) - i) / ((r : ℝ) * k - i)) := by
  induction t with
  | zero =>
    have h0 : shortenedTargets k 0 j = fun _ => k := by
      funext i
      by_cases hij : i = j
      · subst i
        simp [shortenedTargets]
      · simp [shortenedTargets, Function.update_of_ne hij]
    simp [h0]
  | succ t ih =>
    rw [coefficient_step_real hr k t (by omega) j, ih (by omega), Finset.prod_range_succ, mul_assoc]

theorem multinomial_le_colour_power {r : ℕ} (h : Fin r → ℕ) :
    Nat.multinomial Finset.univ h ≤ r ^ (∑ i, h i) := by
  classical
  let m := ∑ i, h i
  have hm : h ∈ Finset.piAntidiag Finset.univ m :=
    Finset.mem_piAntidiag.mpr ⟨rfl, fun _ _ => Finset.mem_univ _⟩
  have hexp := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin r)) (fun _ => (1 : ℕ)) m
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    Nat.cast_id, one_pow, Finset.prod_const_one] at hexp
  rw [hexp]
  exact Finset.single_le_sum (fun i _ => Nat.zero_le (Nat.multinomial Finset.univ i)) hm

#print axioms shortened_multinomial_eq_product
#print axioms multinomial_le_colour_power

end MulticolourRamsey.Recurrence

end

section -- RamseyFallingProduct


namespace MulticolourRamsey.Appendix

open Finset

private lemma sum_range_real (t : ℕ) :
    (∑ i ∈ Finset.range t, (i : ℝ)) = (t : ℝ) * ((t : ℝ) - 1) / 2 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    ring

private lemma falling_ratio_le (r k i : ℕ) (hr : 2 ≤ r) (hi : i < k) :
    ((k : ℝ) - i) / ((r : ℝ) * k - i) ≤
      (1 / (r : ℝ)) * Real.exp ((-((r : ℝ) - 1) / ((r : ℝ) * k)) * i) := by
  have hr1 : 1 ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  have hr0 : 0 < (r : ℝ) := by linarith
  have hk0 : 0 ≤ (k : ℝ) := by positivity
  have hik : (i : ℝ) < (k : ℝ) := by exact_mod_cast hi
  have him : (i : ℝ) < (r : ℝ) * k :=
    hik.trans_le (le_mul_of_one_le_left hk0 hr1)
  have hd : 0 < (r : ℝ) * k - i := sub_pos.mpr him
  have hratio : ((k : ℝ) - i) / ((r : ℝ) * k - i) =
      (1 / (r : ℝ)) * (1 - (((r : ℝ) - 1) * i) / ((r : ℝ) * k - i)) := by
    let z : ℝ := (r : ℝ) * k - i
    have hz : z ≠ 0 := hd.ne'
    change ((k : ℝ) - i) / z = (1 / (r : ℝ)) * (1 - (((r : ℝ) - 1) * i) / z)
    have hn : (r : ℝ) * ((k : ℝ) - i) = z - (((r : ℝ) - 1) * i) := by
      dsimp [z]
      ring
    calc
      _ = (1 / (r : ℝ)) * (((r : ℝ) * ((k : ℝ) - i)) / z) := by
        rw [← mul_div_assoc, one_div, ← mul_assoc, inv_mul_cancel₀ hr0.ne', one_mul]
      _ = _ := by rw [hn, sub_div, div_self hz]
  rw [hratio]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hnum : 0 ≤ (((r : ℝ) - 1) * i) := mul_nonneg (by linarith) (by positivity)
  have hle : (((r : ℝ) - 1) * i) / ((r : ℝ) * k) ≤
      (((r : ℝ) - 1) * i) / ((r : ℝ) * k - i) :=
    div_le_div_of_nonneg_left hnum hd (sub_le_self _ (by positivity))
  have hexpand : -((r : ℝ) - 1) / ((r : ℝ) * k) * i =
      -((((r : ℝ) - 1) * i) / ((r : ℝ) * k)) := by ring
  have hlinear := Real.add_one_le_exp (((-((r : ℝ) - 1) / ((r : ℝ) * k)) * i))
  rw [hexpand] at hlinear ⊢
  exact (by linarith : 1 - (((r : ℝ) - 1) * i) / ((r : ℝ) * k - i) ≤
    -((((r : ℝ) - 1) * i) / ((r : ℝ) * k)) + 1).trans hlinear

/-- The falling-product estimate used in the proof of Lemma A.1. -/
theorem fallingProductBound (r k t : ℕ) (hr : 2 ≤ r) (ht : 3 ≤ t) (htk : t ≤ k) :
    (r : ℝ) ^ (r*k) *
        (∏ i ∈ range t, ((k : ℝ) - i) / ((r : ℝ) * k - i)) ≤
      Real.exp (-(((r : ℝ) - 1) * (t : ℝ)^2 / (3 * (r : ℝ) * k))) *
        (r : ℝ) ^ (r*k - t) := by
  have hr1 : 1 ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  have hr0 : 0 < (r : ℝ) := by linarith
  have hk0 : 0 < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let a := -((r : ℝ) - 1) / ((r : ℝ) * k)
  have hprod : (∏ i ∈ range t, ((k : ℝ) - i) / ((r : ℝ) * k - i)) ≤
      ∏ i ∈ range t, (1 / (r : ℝ)) * Real.exp (a * i) := by
    apply Finset.prod_le_prod
    · intro i hi
      have hil : i < k := (Finset.mem_range.1 hi).trans_le htk
      have hri : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast hil.le
      apply div_nonneg (sub_nonneg.mpr hri)
      have hrk := le_mul_of_one_le_left hk0.le hr1
      exact sub_nonneg.mpr (hri.trans hrk)
    · intro i hi
      exact falling_ratio_le r k i hr ((Finset.mem_range.1 hi).trans_le htk)
  have hsumexp :
      (∏ i ∈ range t, (1 / (r : ℝ)) * Real.exp (a * i)) =
      (1 / (r : ℝ)) ^ t * Real.exp (a * ((t : ℝ) * ((t : ℝ) - 1) / 2)) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← Real.exp_sum,
      ← Finset.mul_sum, sum_range_real]
  have ht3 : 3 ≤ (t : ℝ) := by exact_mod_cast ht
  have hb : ((t : ℝ)^2 / 3) ≤ (t : ℝ) * ((t : ℝ) - 1) / 2 := by
    nlinarith [mul_nonneg (show 0 ≤ (t : ℝ) - 3 by linarith) (show 0 ≤ (t : ℝ) by positivity)]
  have ha : a ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
  have hexp :
      a * ((t : ℝ) * ((t : ℝ) - 1) / 2) ≤
      -(((r : ℝ) - 1) * (t : ℝ)^2 / (3 * (r : ℝ) * k)) := by
    calc
      _ ≤ a * ((t : ℝ)^2 / 3) := mul_le_mul_of_nonpos_left hb ha
      _ = _ := by
        dsimp [a]
        field_simp
  have htn : t ≤ r*k := htk.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hsplit : (r : ℝ) ^ (r*k - t) * (r : ℝ) ^ t = (r : ℝ) ^ (r*k) := by
    rw [← pow_add, Nat.sub_add_cancel htn]
  have hcancel : (r : ℝ) ^ (r*k) * (1 / (r : ℝ)) ^ t = (r : ℝ) ^ (r*k - t) := by
    rw [div_pow, one_pow, mul_one_div, ← hsplit, mul_div_cancel_right₀ _ (pow_ne_zero _ hr0.ne')]
  calc
    _ ≤ (r : ℝ) ^ (r*k) * ((1 / (r : ℝ)) ^ t *
        Real.exp (a * ((t : ℝ) * ((t : ℝ) - 1) / 2))) :=
      mul_le_mul_of_nonneg_left (hprod.trans_eq hsumexp) (by positivity)
    _ = Real.exp (a * ((t : ℝ) * ((t : ℝ) - 1) / 2)) * (r : ℝ) ^ (r*k-t) := by
      rw [← mul_assoc, hcancel, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hexp) (by positivity)

#print axioms fallingProductBound

end MulticolourRamsey.Appendix

end

section -- RamseyAppendixCoefficient


namespace MulticolourRamsey.Appendix

open Finset MulticolourRamsey.Recurrence

/-- The single-shortened multinomial estimate in Balister et al., Lemma A.1. -/
theorem shortened_multinomial_le (r k t : ℕ) (hr : 2 ≤ r)
    (ht : 3 ≤ t) (htk : t ≤ k) (j : Fin r) :
    (Nat.multinomial Finset.univ (shortenedTargets k t j) : ℝ) ≤
      Real.exp (-(((r : ℝ) - 1) * (t : ℝ)^2 / (3 * (r : ℝ) * k))) *
        (r : ℝ) ^ (r*k - t) := by
  have hrpos : 0 < r := by omega
  have hr1 : 1 ≤ (r : ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  rw [shortened_multinomial_eq_product hrpos k t htk j]
  have hNat : Nat.multinomial (Finset.univ : Finset (Fin r)) (fun _ => k) ≤ r ^ (r*k) := by
    simpa using multinomial_le_colour_power (fun _ : Fin r => k)
  have hReal : (Nat.multinomial (Finset.univ : Finset (Fin r)) (fun _ => k) : ℝ) ≤
      (r : ℝ) ^ (r*k) := by exact_mod_cast hNat
  have hp : 0 ≤ ∏ i ∈ Finset.range t, (((k : ℝ) - i) / ((r : ℝ) * k - i)) := by
    apply Finset.prod_nonneg
    intro i hi
    have hi' : i ≤ k := (Finset.mem_range.mp hi).le.trans htk
    have hic : (i : ℝ) ≤ (k : ℝ) := by exact_mod_cast hi'
    apply div_nonneg (sub_nonneg.mpr hic)
    exact sub_nonneg.mpr (hic.trans (le_mul_of_one_le_left (by positivity) hr1))
  exact (mul_le_mul_of_nonneg_right hReal hp).trans (fallingProductBound r k t hr ht htk)

#print axioms shortened_multinomial_le

end MulticolourRamsey.Appendix

end

namespace MulticolourRamsey

theorem _root_.solution (r k t : ℕ) (hr : 2 ≤ r) (ht : 3 ≤ t) (htk : t ≤ k) (j : Fin r) :
    (Nat.multinomial (Finset.univ : Finset (Fin r)) (Function.update (fun _ => k) j (k - t)) : ℝ) ≤
      Real.exp (-(((r : ℝ) - 1) * (t : ℝ)^2 / (3 * (r : ℝ) * k))) *
        (r : ℝ) ^ (r*k - t) := MulticolourRamsey.Appendix.shortened_multinomial_le r k t hr ht htk j

end MulticolourRamsey
