-- Prove2me | solution 1 for PolyEulerFlow.lemma_27
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T11:54:29.183953+00:00
-- url     : https://prove2.me/submissions/c9b637ef-ee9e-494e-8a4f-e479c0d6efaf

import Mathlib
import Definitions.hex_13.hex_36.Def_PolyEulerFlow_eulerOrbit

open PolyEulerFlow

lemma pef27_telescope (f : ℕ → ℝ) (m n : ℕ) (h : m ≤ n) :
    ∑ k ∈ Finset.Ico m n, (f (k + 1) - f k) = f n - f m := by
  induction n, h using Nat.le_induction with
  | base => simp
  | succ n hmn ih => rw [Finset.sum_Ico_succ_top hmn, ih]; ring

lemma pef27_succ (η : ℕ → ℝ) (k : ℕ) : physTime η (k + 1) = physTime η k + η k := by
  simp [physTime, Finset.sum_range_succ]

lemma pef27_diff (η : ℕ → ℝ) (m n : ℕ) (h : m ≤ n) :
    physTime η n - physTime η m = ∑ k ∈ Finset.Ico m n, η k := by
  rw [← pef27_telescope (physTime η) m n h]
  exact Finset.sum_congr rfl fun k _ => by rw [pef27_succ]; ring

lemma pef27_step1 (b e : ℝ) (hb : 0 < b) (he0 : 0 < e) (he1 : e ≤ 1) :
    b * e ≤ Real.exp b * (1 - Real.exp (-b * e)) := by
  have h1 : b * e + 1 ≤ Real.exp (b * e) := Real.add_one_le_exp _
  have h2 : Real.exp (b * e) * Real.exp (-b * e) = 1 := by
    rw [← Real.exp_add]; simp
  have h3 : 1 ≤ Real.exp b * Real.exp (-b * e) := by
    rw [← Real.exp_add]; apply Real.one_le_exp; nlinarith
  have h4 : b * e * Real.exp (-b * e) ≤ 1 - Real.exp (-b * e) := by nlinarith [Real.exp_pos (-b * e)]
  have hbe : 0 ≤ b * e := by positivity
  nlinarith [Real.exp_pos b]

lemma pef27_part1 (η : ℕ → ℝ) (hη : ∀ k, 0 < η k ∧ η k ≤ 1) (m n : ℕ) (hmn : m ≤ n)
    (b : ℝ) (hb : 0 < b) :
    ∑ k ∈ Finset.Ico m n, η k * Real.exp (-b * (physTime η k - physTime η m))
      ≤ Real.exp b / b := by
  set t := physTime η
  have key : ∀ k ∈ Finset.Ico m n, η k * Real.exp (-b * (t k - t m)) ≤
      Real.exp b / b * (Real.exp (-b * (t k - t m)) - Real.exp (-b * (t (k + 1) - t m))) := by
    intro k _
    have hs : -b * (t (k + 1) - t m) = -b * (t k - t m) + -b * η k := by
      simp only [t, pef27_succ]; ring
    rw [hs, Real.exp_add]
    have := pef27_step1 b (η k) hb (hη k).1 (hη k).2
    have hE := Real.exp_pos (-b * (t k - t m))
    rw [div_mul_eq_mul_div, le_div_iff₀ hb]
    nlinarith
  refine (Finset.sum_le_sum key).trans ?_
  rw [← Finset.mul_sum]
  have hsum : ∑ k ∈ Finset.Ico m n,
      (Real.exp (-b * (t k - t m)) - Real.exp (-b * (t (k + 1) - t m)))
      = 1 - Real.exp (-b * (t n - t m)) := by
    have h := pef27_telescope (fun k => -Real.exp (-b * (t k - t m))) m n hmn
    simp only [sub_self, mul_zero, Real.exp_zero] at h
    rw [Finset.sum_congr rfl fun k _ => (neg_sub_neg _ _).symm, h]; ring
  rw [hsum]
  have := Real.exp_pos (-b * (t n - t m))
  have : 0 < Real.exp b / b := by positivity
  nlinarith

theorem solution (η : ℕ → ℝ) (hη : ∀ k, 0 < η k ∧ η k ≤ 1) (m n : ℕ) (hmn : m < n) :
    let t := PolyEulerFlow.physTime η
    (∀ b : ℝ, 0 < b →
      ∑ k ∈ Finset.Ico m n, η k * Real.exp (-b * (t k - t m)) ≤ Real.exp b / b) ∧
    (∀ b : ℝ, 0 < b →
      ∑ k ∈ Finset.Ico m n, η k * Real.exp (b * (t k - t m)) ≤ (Real.exp (b * (t n - t m)) - 1) / b) ∧
    (∀ lam a : ℝ, 0 < lam → lam < a →
      ∑ k ∈ Finset.Ico m n, η k * Real.exp (-lam * (t n - t (k + 1))) * Real.exp (-a * (t k - t m))
        ≤ Real.exp a / (a - lam) * Real.exp (-lam * (t n - t m))) ∧
    (∀ lam : ℝ, 0 < lam → lam ≤ 1 →
      ∏ k ∈ Finset.Ico m n, (1 - lam * η k) ≤ Real.exp (-lam * (t n - t m))) ∧
    (∀ lam : ℝ, -1 < lam →
      (1 + lam) ^ (t n - t m) ≤ ∏ k ∈ Finset.Ico m n, (1 + lam * η k)) := by
  intro t
  refine ⟨fun b hb => pef27_part1 η hη m n hmn.le b hb, ?_, ?_, ?_, ?_⟩
  · intro b hb
    have key : ∀ k ∈ Finset.Ico m n, η k * Real.exp (b * (t k - t m)) ≤
        (Real.exp (b * (t (k + 1) - t m)) - Real.exp (b * (t k - t m))) / b := by
      intro k _
      have hs : b * (t (k + 1) - t m) = b * (t k - t m) + b * η k := by
        simp only [t, pef27_succ]; ring
      rw [hs, Real.exp_add, le_div_iff₀ hb]
      have h1 : b * η k + 1 ≤ Real.exp (b * η k) := Real.add_one_le_exp _
      have hE := Real.exp_pos (b * (t k - t m))
      nlinarith
    refine (Finset.sum_le_sum key).trans (le_of_eq ?_)
    rw [← Finset.sum_div, pef27_telescope (fun k => Real.exp (b * (t k - t m))) m n hmn.le]
    simp
  · intro lam a hlam hla
    have hc : 0 < a - lam := by linarith
    have key : ∀ k ∈ Finset.Ico m n,
        η k * Real.exp (-lam * (t n - t (k + 1))) * Real.exp (-a * (t k - t m)) ≤
        Real.exp (-lam * (t n - t m)) * Real.exp lam *
          (η k * Real.exp (-(a - lam) * (t k - t m))) := by
      intro k _
      have hs : -lam * (t n - t (k + 1)) =
          -lam * (t n - t m) + lam * η k + lam * (t k - t m) := by
        simp only [t, pef27_succ]; ring
      have hs2 : -(a - lam) * (t k - t m) = lam * (t k - t m) + -a * (t k - t m) := by ring
      rw [hs, hs2, Real.exp_add, Real.exp_add, Real.exp_add]
      have h1 : Real.exp (lam * η k) ≤ Real.exp lam := by
        apply Real.exp_le_exp.mpr; nlinarith [hη k]
      have hpos : 0 ≤ Real.exp (-lam * (t n - t m)) * η k * Real.exp (lam * (t k - t m)) *
          Real.exp (-a * (t k - t m)) := by
        have := (hη k).1; positivity
      nlinarith
    refine (Finset.sum_le_sum key).trans ?_
    rw [← Finset.mul_sum]
    have h := pef27_part1 η hη m n hmn.le (a - lam) hc
    have hE : Real.exp (a - lam) = Real.exp a * Real.exp (-lam) := by
      rw [← Real.exp_add]; ring_nf
    have hl : Real.exp lam * Real.exp (-lam) = 1 := by rw [← Real.exp_add]; simp
    have hP : 0 < Real.exp (-lam * (t n - t m)) * Real.exp lam := by positivity
    calc _ ≤ Real.exp (-lam * (t n - t m)) * Real.exp lam * (Real.exp (a - lam) / (a - lam)) :=
          mul_le_mul_of_nonneg_left h hP.le
      _ = _ := by
          rw [hE]; field_simp
          linear_combination hl
  · intro lam hlam hlam1
    rw [pef27_diff η m n hmn.le, Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_le_prod
    · intro k _; nlinarith [hη k]
    · intro k _
      have := Real.add_one_le_exp (-lam * η k)
      linarith
  · intro lam hlam
    rw [pef27_diff η m n hmn.le, Real.rpow_sum_of_pos (by linarith)]
    apply Finset.prod_le_prod
    · intro k _; exact Real.rpow_nonneg (by linarith) _
    · intro k _
      have := rpow_one_add_le_one_add_mul_self (s := lam) (by linarith) (hη k).1.le (hη k).2
      linarith
