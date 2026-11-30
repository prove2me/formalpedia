-- Prove2me | solution 1 for FoundationsML.MultiClass.decision_tree_weak_split_nondegenerate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:28:44.457678+00:00
-- url     : https://prove2.me/submissions/f1570772-6f20-40b0-b4f7-9af23e3421e5

import Mathlib

theorem solution {Ω : Type*} [Fintype Ω] (P : Ω → ℝ) (hP0 : ∀ x, 0 ≤ P x)
    (hP1 : ∑ x, P x = 1) (f h : Ω → Bool) (γ : ℝ) (hγ : 0 < γ) :
    let q : ℝ := ∑ x, if f x then P x else 0
    let τ : ℝ := ∑ x, if h x then P x else 0
    let r : ℝ := (∑ x, if f x ∧ h x then P x else 0) / τ
    let p : ℝ := (∑ x, if f x ∧ ¬ h x then P x else 0) / (1 - τ)
    let P' : Ω → ℝ := fun x => if f x then P x / (2 * q) else P x / (2 * (1 - q))
    (∑ x, if h x ≠ f x then P' x else 0) ≤ 1 / 2 - γ →
      γ * (q * (1 - q)) ≤ τ * (1 - τ) * (r - p) := by
  intro q τ r p P' herr
  set a : ℝ := ∑ x, if f x ∧ h x then P x else 0 with ha
  set b : ℝ := ∑ x, if f x ∧ ¬ h x then P x else 0 with hb
  set c : ℝ := ∑ x, if ¬ f x ∧ h x then P x else 0 with hc
  set d : ℝ := ∑ x, if ¬ f x ∧ ¬ h x then P x else 0 with hd
  have ha0 : 0 ≤ a := Finset.sum_nonneg (fun x _ => by split_ifs <;> simp [hP0])
  have hb0 : 0 ≤ b := Finset.sum_nonneg (fun x _ => by split_ifs <;> simp [hP0])
  have hc0 : 0 ≤ c := Finset.sum_nonneg (fun x _ => by split_ifs <;> simp [hP0])
  have hd0 : 0 ≤ d := Finset.sum_nonneg (fun x _ => by split_ifs <;> simp [hP0])
  have hsum : a + b + c + d = 1 := by
    rw [← hP1, ha, hb, hc, hd, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro x _
    cases f x <;> cases h x <;> simp
  have hq : q = a + b := by
    simp only [q, ha, hb, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro x _
    cases f x <;> cases h x <;> simp
  have hτ : τ = a + c := by
    simp only [τ, ha, hc, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro x _
    cases f x <;> cases h x <;> simp
  have herr' : (∑ x, if h x ≠ f x then P' x else 0) = b / (2 * q) + c / (2 * (1 - q)) := by
    rw [div_eq_mul_inv b, div_eq_mul_inv c, hb, hc, Finset.sum_mul, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro x _
    simp only [P']
    cases f x <;> cases h x <;> simp [div_eq_mul_inv]
  rw [herr'] at herr
  have h1q : 1 - q = c + d := by rw [hq]; linarith
  have h1τ : 1 - τ = b + d := by rw [hτ]; linarith
  -- key identity: τ(1-τ)(r-p) = ad - bc when 0 < τ < 1
  rcases eq_or_lt_of_le (show 0 ≤ τ by rw [hτ]; linarith) with hτ0 | hτ0
  · -- τ = 0: then a = c = 0, error = 1/2 unless q = 0
    have hac : a = 0 ∧ c = 0 := by constructor <;> linarith
    rcases eq_or_lt_of_le (show 0 ≤ q by rw [hq]; linarith) with hq0 | hq0
    · rw [← hq0, ← hτ0]; simp
    · exfalso
      have : b / (2 * q) = 1 / 2 := by
        rw [hq, hac.1, zero_add] at *; field_simp
      rw [this, hac.2, zero_div, add_zero] at herr; linarith
  rcases eq_or_lt_of_le (show τ ≤ 1 by rw [hτ]; linarith) with hτ1 | hτ1
  · -- τ = 1: b = d = 0
    have hbd : b = 0 ∧ d = 0 := by constructor <;> linarith
    rcases eq_or_lt_of_le (show q ≤ 1 by rw [hq]; linarith) with hq1 | hq1
    · rw [hq1, hτ1]; simp
    · exfalso
      have hcq : c / (2 * (1 - q)) = 1 / 2 := by
        rw [h1q, hbd.2, add_zero]
        have : 0 < c := by
          have : 0 < 1 - q := by linarith
          rw [h1q, hbd.2] at this; linarith
        field_simp
      rw [hcq, hbd.1, zero_div, zero_add] at herr; linarith
  have hkey : τ * (1 - τ) * (r - p) = a * d - b * c := by
    simp only [r, p]
    rw [← ha, ← hb]
    have hne1 : τ ≠ 0 := hτ0.ne'
    have hne2 : 1 - τ ≠ 0 := by linarith
    field_simp
    rw [h1τ, hτ]; ring
  rw [hkey]
  -- now 0 < τ < 1
  rcases eq_or_lt_of_le (show 0 ≤ q by rw [hq]; linarith) with hq0 | hq0
  · have hab : a = 0 ∧ b = 0 := by constructor <;> linarith
    rw [← hq0, hab.1, hab.2]; simp
  rcases eq_or_lt_of_le (show q ≤ 1 by rw [hq]; linarith) with hq1 | hq1
  · have hcd : c = 0 ∧ d = 0 := by constructor <;> linarith
    rw [hq1, hcd.1, hcd.2]; simp
  have h1q0 : 0 < 1 - q := by linarith
  -- clear denominators in herr
  have hb' : b / (2 * q) = b * (1 - q) / (2 * (q * (1 - q))) := by field_simp
  have hc' : c / (2 * (1 - q)) = c * q / (2 * (q * (1 - q))) := by field_simp
  rw [hb', hc', ← add_div, div_le_iff₀ (by positivity)] at herr
  have hqq : q * (1 - q) = (a + b) * (c + d) := by rw [h1q, hq]
  have : b * (1 - q) + c * q ≤ (1 / 2 - γ) * (2 * (q * (1 - q))) := herr
  rw [h1q, hq] at this
  rw [hqq]
  have hpos : 0 ≤ (a + b) * (c + d) := by positivity
  nlinarith
