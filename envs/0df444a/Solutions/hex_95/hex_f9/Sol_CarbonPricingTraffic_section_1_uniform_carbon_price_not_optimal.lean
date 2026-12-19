-- Prove2me | solution 1 for CarbonPricingTraffic.section_1_uniform_carbon_price_not_optimal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T16:52:07.608622+00:00
-- url     : https://prove2.me/submissions/48c5eead-3efd-4eb1-b62a-77ed1cf2b141

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution :
    let N : Inst := { I := Unit, P := fun _ => Fin 3, d := fun _ => 4, d_pos := fun _ => by norm_num }
    let τ : N.Flow → N.Flow := fun x ip => x ip + if (ip.2 : Fin 3) = 1 then 1 else 0
    let g0 : N.Path → ℝ := fun ip => ((ip.2 : Fin 3) : ℕ)
    let S : ℝ → N.Flow → ℝ := fun σ x => ∑ ip, τ x ip * x ip + σ * N.G1 g0 x
    ∀ σ : ℝ, 0 ≤ σ → σ < 3 →
      ∃ xs ∈ N.feasible, (∀ y ∈ N.feasible, S σ xs ≤ S σ y) ∧
        ∀ l : ℝ, ∀ x ∈ N.WE1 τ g0 l, S σ xs < S σ x := by
  intro N τ g0 S σ hσ0 hσ3
  have hsum : ∀ f : N.Path → ℝ, ∑ ip, f ip = f ⟨(), 0⟩ + f ⟨(), 1⟩ + f ⟨(), 2⟩ := by
    intro f
    rw [Fintype.sum_sigma, Fintype.sum_unique]
    exact Fin.sum_univ_three (fun p => f ⟨default, p⟩)
  have hall : ∀ ip : N.Path, ip = ⟨(), 0⟩ ∨ ip = ⟨(), 1⟩ ∨ ip = ⟨(), 2⟩ := by
    rintro ⟨u, p⟩
    have hu : u = () := rfl
    subst hu
    fin_cases p
    · left; rfl
    · right; left; rfl
    · right; right; rfl
  have hfeas : ∀ x : N.Flow, x ∈ N.feasible ↔ 0 ≤ x ⟨(), 0⟩ ∧ 0 ≤ x ⟨(), 1⟩ ∧ 0 ≤ x ⟨(), 2⟩ ∧
      x ⟨(), 0⟩ + x ⟨(), 1⟩ + x ⟨(), 2⟩ = 4 := by
    intro x
    constructor
    · rintro ⟨h0, hd⟩
      refine ⟨h0 _, h0 _, h0 _, ?_⟩
      have := hd ()
      rw [Fin.sum_univ_three] at this
      exact this
    · rintro ⟨h0, h1, h2, hs⟩
      refine ⟨fun ip => ?_, fun i => ?_⟩
      · rcases hall ip with rfl | rfl | rfl
        · exact h0
        · exact h1
        · exact h2
      · show ∑ p : Fin 3, x ⟨i, p⟩ = 4
        rw [Fin.sum_univ_three]; exact hs
  have f21 : ¬ ((2 : Fin 3) = 1) := by decide
  have f20 : ¬ ((2 : Fin 3) = 0) := by decide
  have hτ0 : ∀ x : N.Flow, τ x ⟨(), 0⟩ = x ⟨(), 0⟩ := fun x => by simp +decide [τ]
  have hτ1 : ∀ x : N.Flow, τ x ⟨(), 1⟩ = x ⟨(), 1⟩ + 1 := fun x => by simp +decide [τ]
  have hτ2 : ∀ x : N.Flow, τ x ⟨(), 2⟩ = x ⟨(), 2⟩ := fun x => by
    show x ⟨(), 2⟩ + (if (2 : Fin 3) = 1 then (1 : ℝ) else 0) = _
    rw [if_neg f21, add_zero]
  have hg0 : g0 ⟨(), 0⟩ = 0 := by simp [g0]
  have hg1 : g0 ⟨(), 1⟩ = 1 := by simp [g0]
  have hg2 : g0 ⟨(), 2⟩ = 2 := by simp [g0]
  have hS : ∀ y : N.Flow, S σ y = y ⟨(), 0⟩ * y ⟨(), 0⟩ + (y ⟨(), 1⟩ + 1) * y ⟨(), 1⟩ +
      y ⟨(), 2⟩ * y ⟨(), 2⟩ + σ * (y ⟨(), 1⟩ + 2 * y ⟨(), 2⟩) := by
    intro y
    show ∑ ip, τ y ip * y ip + σ * ∑ ip, g0 ip * y ip = _
    rw [hsum, hsum, hτ0, hτ1, hτ2, hg0, hg1, hg2]
    ring
  have hpc : ∀ (l : ℝ) (x : N.Flow) (ip : N.Path),
      Inst.pricedCost τ (N.single g0) (fun _ => l) x ip = τ x ip + l * g0 ip := by
    intro l x ip
    show τ x ip + ∑ _j : Unit, l * g0 ip = _
    rw [Fintype.sum_unique]
  let xs : N.Flow := fun ip =>
    if (ip.2 : Fin 3) = 0 then (3 + σ) / 2 else if (ip.2 : Fin 3) = 1 then 1 else (3 - σ) / 2
  have hx0 : xs ⟨(), 0⟩ = (3 + σ) / 2 := by simp +decide [xs]
  have hx1 : xs ⟨(), 1⟩ = 1 := by simp +decide [xs]
  have hx2 : xs ⟨(), 2⟩ = (3 - σ) / 2 := by
    show (if (2 : Fin 3) = 0 then (3 + σ) / 2 else if (2 : Fin 3) = 1 then 1 else (3 - σ) / 2) = _
    rw [if_neg f20, if_neg f21]
  have hxsF : xs ∈ N.feasible := by
    rw [hfeas, hx0, hx1, hx2]
    refine ⟨by linarith, by norm_num, by linarith, by ring⟩
  have hid : ∀ y ∈ N.feasible, S σ y = S σ xs + ((y ⟨(), 0⟩ - (3 + σ) / 2) ^ 2 +
      (y ⟨(), 1⟩ - 1) ^ 2 + (y ⟨(), 2⟩ - (3 - σ) / 2) ^ 2) := by
    intro y hy
    obtain ⟨_, _, _, hs⟩ := (hfeas y).1 hy
    rw [hS, hS, hx0, hx1, hx2]
    linear_combination (3 + σ) * hs
  refine ⟨xs, hxsF, fun y hy => ?_, fun l x hx => ?_⟩
  · rw [hid y hy]
    nlinarith [sq_nonneg (y ⟨(), 0⟩ - (3 + σ) / 2), sq_nonneg (y ⟨(), 1⟩ - 1),
      sq_nonneg (y ⟨(), 2⟩ - (3 - σ) / 2)]
  · by_contra hcon
    push Not at hcon
    rw [hid x hx.1] at hcon
    have e0 : x ⟨(), 0⟩ = (3 + σ) / 2 := by
      nlinarith [sq_nonneg (x ⟨(), 0⟩ - (3 + σ) / 2), sq_nonneg (x ⟨(), 1⟩ - 1),
        sq_nonneg (x ⟨(), 2⟩ - (3 - σ) / 2)]
    have e1 : x ⟨(), 1⟩ = 1 := by
      nlinarith [sq_nonneg (x ⟨(), 0⟩ - (3 + σ) / 2), sq_nonneg (x ⟨(), 1⟩ - 1),
        sq_nonneg (x ⟨(), 2⟩ - (3 - σ) / 2)]
    have e2 : x ⟨(), 2⟩ = (3 - σ) / 2 := by
      nlinarith [sq_nonneg (x ⟨(), 0⟩ - (3 + σ) / 2), sq_nonneg (x ⟨(), 1⟩ - 1),
        sq_nonneg (x ⟨(), 2⟩ - (3 - σ) / 2)]
    have hw : ∀ p q : Fin 3, 0 < x ⟨(), p⟩ →
        τ x ⟨(), p⟩ + l * g0 ⟨(), p⟩ ≤ τ x ⟨(), q⟩ + l * g0 ⟨(), q⟩ := by
      intro p q hp
      rw [← hpc, ← hpc]
      exact hx.2 () p q hp
    have c02 := hw 0 2 (by rw [e0]; linarith)
    have c20 := hw 2 0 (by rw [e2]; linarith)
    have c10 := hw 1 0 (by rw [e1]; norm_num)
    rw [hτ0, hτ2, hg0, hg2, e0, e2] at c02 c20
    rw [hτ1, hτ0, hg1, hg0, e1, e0] at c10
    linarith
