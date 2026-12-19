-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_affine_multi_reciprocity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:26:56.4013+00:00
-- url     : https://prove2.me/submissions/3ae4a103-7807-448e-9785-d7080b23a8ea

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J]
    (A : N.Path → N.Path → ℝ) (hsym : ∀ p q, A p q = A q p) (b : N.Path → ℝ)
    (g0 : J → N.Path → ℝ) (l₀ u w : J → ℝ) (x₀ x₁ x₂ : N.Flow) :
    let τ : N.Flow → N.Flow := fun x p => ∑ q, A p q * x q + b p
    let c : (J → ℝ) → N.Flow → N.Flow := fun l => Inst.pricedCost τ (Inst.constExt g0) l
    x₀ ∈ N.WE τ (Inst.constExt g0) l₀ → x₁ ∈ N.WE τ (Inst.constExt g0) (l₀ + u) →
    x₂ ∈ N.WE τ (Inst.constExt g0) (l₀ + w) →
    (∀ ip : N.Path, (∀ q : N.P ip.1, c l₀ x₀ ip ≤ c l₀ x₀ ⟨ip.1, q⟩) ↔
      (∀ q : N.P ip.1, c (l₀ + u) x₁ ip ≤ c (l₀ + u) x₁ ⟨ip.1, q⟩)) →
    (∀ ip : N.Path, (∀ q : N.P ip.1, c l₀ x₀ ip ≤ c l₀ x₀ ⟨ip.1, q⟩) ↔
      (∀ q : N.P ip.1, c (l₀ + w) x₂ ip ≤ c (l₀ + w) x₂ ⟨ip.1, q⟩)) →
    ∑ j, u j * (Inst.totalExt (Inst.constExt g0) j x₂ - Inst.totalExt (Inst.constExt g0) j x₀) =
      ∑ j, w j * (Inst.totalExt (Inst.constExt g0) j x₁ -
        Inst.totalExt (Inst.constExt g0) j x₀) := by
  intro τ c hx₀ hx₁ hx₂ hT₁ hT₂
  set cheap : N.Path → Prop := fun ip => ∀ q : N.P ip.1, c l₀ x₀ ip ≤ c l₀ x₀ ⟨ip.1, q⟩ with hcheap
  -- off the tight set every flow vanishes
  have hoff : ∀ (l : J → ℝ) (x : N.Flow), x ∈ N.WE τ (Inst.constExt g0) l →
      (∀ ip : N.Path, cheap ip ↔ ∀ q : N.P ip.1, c l x ip ≤ c l x ⟨ip.1, q⟩) →
      ∀ ip, ¬ cheap ip → x ip = 0 := by
    rintro l x hx hT ⟨i, p⟩ hnc
    by_contra hne
    have hpos : 0 < x ⟨i, p⟩ := lt_of_le_of_ne (hx.1.1 _) (Ne.symm hne)
    exact hnc ((hT ⟨i, p⟩).2 fun q => hx.2 i p q hpos)
  -- costs are constant on the tight set of each commodity
  have hconst : ∀ (l : J → ℝ) (x : N.Flow),
      (∀ ip : N.Path, cheap ip ↔ ∀ q : N.P ip.1, c l x ip ≤ c l x ⟨ip.1, q⟩) →
      ∀ (i : N.I) (p q : N.P i), cheap ⟨i, p⟩ → cheap ⟨i, q⟩ →
        c l x ⟨i, p⟩ = c l x ⟨i, q⟩ := by
    intro l x hT i p q hp hq
    exact le_antisymm ((hT ⟨i, p⟩).1 hp q) ((hT ⟨i, q⟩).1 hq p)
  have hT₀ : ∀ ip : N.Path, cheap ip ↔ ∀ q : N.P ip.1, c l₀ x₀ ip ≤ c l₀ x₀ ⟨ip.1, q⟩ :=
    fun ip => Iff.rfl
  -- orthogonality of a support-respecting, conserving direction to a tight-constant vector
  have orth : ∀ z v : N.Flow, (∀ ip, ¬ cheap ip → z ip = 0) →
      (∀ i, ∑ p : N.P i, z ⟨i, p⟩ = 0) →
      (∀ (i : N.I) (p q : N.P i), cheap ⟨i, p⟩ → cheap ⟨i, q⟩ → v ⟨i, p⟩ = v ⟨i, q⟩) →
      ∑ ip, z ip * v ip = 0 := by
    intro z v hz hsum hv
    rw [Fintype.sum_sigma]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hne : ∃ p0 : N.P i, cheap ⟨i, p0⟩
    · obtain ⟨p0, hp0⟩ := hne
      have : ∀ p : N.P i, z ⟨i, p⟩ * v ⟨i, p⟩ = z ⟨i, p⟩ * v ⟨i, p0⟩ := by
        intro p
        by_cases hp : cheap ⟨i, p⟩
        · rw [hv i p p0 hp hp0]
        · rw [hz _ hp, zero_mul, zero_mul]
      rw [Finset.sum_congr rfl fun p _ => this p, ← Finset.sum_mul, hsum i, zero_mul]
    · push Not at hne
      exact Finset.sum_eq_zero fun p _ => by rw [hz _ (hne p), zero_mul]
  -- conservation
  have hcons : ∀ x : N.Flow, x ∈ N.feasible → ∀ i, ∑ p : N.P i, (x ⟨i, p⟩ - x₀ ⟨i, p⟩) = 0 := by
    intro x hx i
    rw [Finset.sum_sub_distrib, hx.2 i, hx₀.1.2 i, sub_self]
  -- cost differences
  have hdiff : ∀ (a : J → ℝ) (x : N.Flow) (ip : N.Path),
      c (l₀ + a) x ip - c l₀ x₀ ip = ∑ q, A ip q * (x q - x₀ q) + ∑ j, a j * g0 j ip := by
    intro a x ip
    simp only [c, τ, Inst.pricedCost, Inst.constExt, Pi.add_apply, add_mul,
      Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib]
    ring
  have key : ∀ (a : J → ℝ) (x y : N.Flow), x ∈ N.WE τ (Inst.constExt g0) (l₀ + a) →
      y ∈ N.feasible → (∀ ip, ¬ cheap ip → y ip = 0) →
      (∀ ip : N.Path, cheap ip ↔ ∀ q : N.P ip.1, c (l₀ + a) x ip ≤ c (l₀ + a) x ⟨ip.1, q⟩) →
      ∑ ip, (y ip - x₀ ip) * (∑ q, A ip q * (x q - x₀ q) + ∑ j, a j * g0 j ip) = 0 := by
    intro a x y hx hy hyoff hT
    have h := orth (fun ip => y ip - x₀ ip) (fun ip => c (l₀ + a) x ip - c l₀ x₀ ip)
      (fun ip hnc => by
        show y ip - x₀ ip = 0
        rw [hyoff ip hnc, hoff l₀ x₀ hx₀ hT₀ ip hnc, sub_self])
      (hcons y hy)
      (fun i p q hp hq => by
        show c (l₀ + a) x ⟨i, p⟩ - c l₀ x₀ ⟨i, p⟩ = c (l₀ + a) x ⟨i, q⟩ - c l₀ x₀ ⟨i, q⟩
        rw [hconst _ _ hT i p q hp hq, hconst _ _ hT₀ i p q hp hq])
    simpa only [hdiff] using h
  have hx₁off := hoff _ _ hx₁ hT₁
  have hx₂off := hoff _ _ hx₂ hT₂
  have k1 := key u x₁ x₂ hx₁ hx₂.1 hx₂off hT₁
  have k2 := key w x₂ x₁ hx₂ hx₁.1 hx₁off hT₂
  -- split the sums
  have split : ∀ (a : J → ℝ) (y x : N.Flow),
      ∑ ip, (y ip - x₀ ip) * (∑ q, A ip q * (x q - x₀ q) + ∑ j, a j * g0 j ip) =
        ∑ ip, (y ip - x₀ ip) * ∑ q, A ip q * (x q - x₀ q) +
          ∑ j, a j * (Inst.totalExt (Inst.constExt g0) j y -
            Inst.totalExt (Inst.constExt g0) j x₀) := by
    intro a y x
    simp only [mul_add, Finset.sum_add_distrib, Inst.totalExt, Inst.constExt,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ip _ => by ring
  have hQ : ∑ ip, (x₂ ip - x₀ ip) * ∑ q, A ip q * (x₁ q - x₀ q) =
      ∑ ip, (x₁ ip - x₀ ip) * ∑ q, A ip q * (x₂ q - x₀ q) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
      rw [hsym q p]; ring
  rw [split] at k1 k2
  linarith
