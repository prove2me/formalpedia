-- Prove2me | solution 1 for RobustOpt2009.RobustMDP.RobustDP.likelihood_level_concave
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:42:07.216112+00:00
-- url     : https://prove2.me/submissions/2f679f31-72d1-4e5f-a309-18a56032d5e6

import Mathlib

namespace RDPLLC

lemma lik_convex {n : ℕ} (q : Fin n → ℝ) (hqpos : ∀ j, 0 < q j) (p p' : Fin n → ℝ)
    (hpp : ∀ j, 0 < p j) (hpp' : ∀ j, 0 < p' j) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ∑ j, q j * Real.log (q j / (a * p j + b * p' j)) ≤
      a * ∑ j, q j * Real.log (q j / p j) + b * ∑ j, q j * Real.log (q j / p' j) := by
  have key : ∀ j, q j * Real.log (q j / (a * p j + b * p' j)) ≤
      a * (q j * Real.log (q j / p j)) + b * (q j * Real.log (q j / p' j)) := by
    intro j
    have hpos : 0 < a * p j + b * p' j := by
      rcases eq_or_lt_of_le ha with h | h
      · rw [← h] at hab ⊢; rw [show b = 1 by linarith]; simpa using hpp' j
      · have := mul_pos h (hpp j); have := mul_nonneg hb (hpp' j).le; linarith
    have hc := (strictConcaveOn_log_Ioi.concaveOn).2 (Set.mem_Ioi.mpr (hpp j))
      (Set.mem_Ioi.mpr (hpp' j)) ha hb hab
    simp only [smul_eq_mul] at hc
    rw [Real.log_div (hqpos j).ne' hpos.ne', Real.log_div (hqpos j).ne' (hpp j).ne',
      Real.log_div (hqpos j).ne' (hpp' j).ne']
    have hq0 := (hqpos j).le
    have e : Real.log (q j) = a * Real.log (q j) + b * Real.log (q j) := by
      rw [← add_mul, hab, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left hc hq0]
  calc _ ≤ ∑ j, (a * (q j * Real.log (q j / p j)) + b * (q j * Real.log (q j / p' j))) :=
        Finset.sum_le_sum fun j _ => key j
    _ = _ := by rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

lemma bdd {n : ℕ} (S : Set (Fin n → ℝ)) (hS : S ⊆ stdSimplex ℝ (Fin n)) (v : Fin n → ℝ) :
    BddAbove ((fun p : Fin n → ℝ => ∑ j, p j * v j) '' S) := by
  refine ⟨∑ j, |v j|, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx' : x ∈ stdSimplex ℝ (Fin n) := hS hx
  refine Finset.sum_le_sum fun j _ => ?_
  have h0 := hx'.1 j
  have h1 : x j ≤ 1 := by
    rw [← hx'.2]; exact Finset.single_le_sum (fun i _ => hx'.1 i) (Finset.mem_univ j)
  calc x j * v j ≤ x j * |v j| := mul_le_mul_of_nonneg_left (le_abs_self _) h0
    _ ≤ 1 * |v j| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    _ = |v j| := one_mul _

end RDPLLC

open RDPLLC in
theorem solution {n : ℕ} (q : Fin n → ℝ) (hq : q ∈ stdSimplex ℝ (Fin n))
    (hqpos : ∀ j, 0 < q j) (v : Fin n → ℝ) :
    ConcaveOn ℝ (Set.Ici 0) (fun ρ : ℝ => sSup ((fun p : Fin n → ℝ => ∑ j, p j * v j) ''
      {p | p ∈ stdSimplex ℝ (Fin n) ∧ (∀ j, 0 < p j) ∧
        ∑ j, q j * Real.log (q j / p j) ≤ ρ})) := by
  set E : ℝ → Set (Fin n → ℝ) := fun ρ =>
    {p | p ∈ stdSimplex ℝ (Fin n) ∧ (∀ j, 0 < p j) ∧
        ∑ j, q j * Real.log (q j / p j) ≤ ρ} with hE
  set φ : ℝ → ℝ := fun ρ => sSup ((fun p : Fin n → ℝ => ∑ j, p j * v j) '' E ρ) with hφ
  have hqE : ∀ ρ, 0 ≤ ρ → q ∈ E ρ := by
    intro ρ hρ
    refine ⟨hq, hqpos, ?_⟩
    have : ∀ j, q j * Real.log (q j / q j) = 0 := fun j => by
      rw [div_self (hqpos j).ne', Real.log_one, mul_zero]
    simp only [this, Finset.sum_const_zero]; exact hρ
  have hsub : ∀ ρ, E ρ ⊆ stdSimplex ℝ (Fin n) := fun ρ p hp => hp.1
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy a b ha hb hab
  simp only [smul_eq_mul]
  show a * φ x + b * φ y ≤ φ (a * x + b * y)
  have hz : 0 ≤ a * x + b * y := add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  -- pointwise: a f(p1) + b f(p2) ≤ φ z
  have pt : ∀ p1 ∈ E x, ∀ p2 ∈ E y,
      a * (∑ j, p1 j * v j) + b * (∑ j, p2 j * v j) ≤ φ (a * x + b * y) := by
    intro p1 hp1 p2 hp2
    have hmem : (a • p1 + b • p2) ∈ E (a * x + b * y) := by
      refine ⟨(convex_stdSimplex ℝ (Fin n)) hp1.1 hp2.1 ha hb hab, fun j => ?_, ?_⟩
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rcases eq_or_lt_of_le ha with h | h
        · rw [← h] at hab ⊢; rw [show b = 1 by linarith]; simpa using hp2.2.1 j
        · have := mul_pos h (hp1.2.1 j); have := mul_nonneg hb (hp2.2.1 j).le; linarith
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have := lik_convex q hqpos p1 p2 hp1.2.1 hp2.2.1 a b ha hb hab
      have h1 := mul_le_mul_of_nonneg_left hp1.2.2 ha
      have h2 := mul_le_mul_of_nonneg_left hp2.2.2 hb
      linarith
    have := le_csSup (bdd _ (hsub _) v) ⟨_, hmem, rfl⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    have e : ∑ j, (a * p1 j + b * p2 j) * v j = a * ∑ j, p1 j * v j + b * ∑ j, p2 j * v j := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [e] at this; exact this
  have hneX : ((fun p : Fin n → ℝ => ∑ j, p j * v j) '' E x).Nonempty := ⟨_, q, hqE x hx, rfl⟩
  have hneY : ((fun p : Fin n → ℝ => ∑ j, p j * v j) '' E y).Nonempty := ⟨_, q, hqE y hy, rfl⟩
  rcases eq_or_lt_of_le ha with ha0 | ha0
  · rw [← ha0] at hab ⊢; rw [show b = 1 by linarith]; simp
  rcases eq_or_lt_of_le hb with hb0 | hb0
  · rw [← hb0] at hab ⊢; rw [show a = 1 by linarith]; simp
  -- both positive
  have step1 : ∀ p2 ∈ E y, a * φ x + b * (∑ j, p2 j * v j) ≤ φ (a * x + b * y) := by
    intro p2 hp2
    have : φ x ≤ (φ (a * x + b * y) - b * ∑ j, p2 j * v j) / a := by
      apply csSup_le hneX
      rintro _ ⟨p1, hp1, rfl⟩
      rw [le_div_iff₀ ha0]
      have := pt p1 hp1 p2 hp2
      linarith
    rw [le_div_iff₀ ha0] at this
    linarith
  have : φ y ≤ (φ (a * x + b * y) - a * φ x) / b := by
    apply csSup_le hneY
    rintro _ ⟨p2, hp2, rfl⟩
    rw [le_div_iff₀ hb0]
    have := step1 p2 hp2
    linarith
  rw [le_div_iff₀ hb0] at this
  linarith
