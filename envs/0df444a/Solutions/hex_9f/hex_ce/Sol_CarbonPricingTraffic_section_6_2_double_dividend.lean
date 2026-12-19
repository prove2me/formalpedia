-- Prove2me | solution 1 for CarbonPricingTraffic.section_6_2_double_dividend
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T12:52:56.33459+00:00
-- url     : https://prove2.me/submissions/70938c8c-3acb-4104-8ccb-d42eea7cf9e9

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun x ip => if (ip.2 : Fin 2) = 0 then x ⟨(), 0⟩ else 1
    let g0 : N.Path → ℝ := fun ip => if (ip.2 : Fin 2) = 0 then 1 else 0
    let T : N.Flow → ℝ := fun x => ∑ ip, τ x ip * x ip
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 → (N.WE1 τ g0 t).Nonempty ∧ ∀ x ∈ N.WE1 τ g0 t,
      x ⟨(), 0⟩ = 1 - t ∧ N.G1 g0 x = 1 - t ∧ T x = 1 - t + t ^ 2) ∧
    (∀ t : ℝ, 0 < t → t < 1 → ∀ x ∈ N.WE1 τ g0 t, ∀ x₀ ∈ N.WE1 τ g0 0,
      N.G1 g0 x < N.G1 g0 x₀ ∧ T x < T x₀) ∧
    (∀ x ∈ N.WE1 τ g0 (1 / 2), ∀ y ∈ N.feasible, T x ≤ T y) := by
  intro N τ g0 T
  have hall : ∀ ip : N.Path, ip = ⟨(), 0⟩ ∨ ip = ⟨(), 1⟩ := by
    rintro ⟨u, p⟩
    have hu : u = () := rfl
    subst hu
    fin_cases p
    · left; rfl
    · right; rfl
  have hsum : ∀ f : N.Path → ℝ, ∑ ip, f ip = f ⟨(), 0⟩ + f ⟨(), 1⟩ := by
    intro f
    rw [Fintype.sum_sigma, Fintype.sum_unique]
    exact Fin.sum_univ_two (fun p => f ⟨default, p⟩)
  have hfeas : ∀ x : N.Flow, x ∈ N.feasible ↔ 0 ≤ x ⟨(), 0⟩ ∧ 0 ≤ x ⟨(), 1⟩ ∧
      x ⟨(), 0⟩ + x ⟨(), 1⟩ = 1 := by
    intro x
    constructor
    · rintro ⟨h0, hd⟩
      refine ⟨h0 _, h0 _, ?_⟩
      have := hd ()
      rw [Fin.sum_univ_two] at this
      exact this
    · rintro ⟨h0, h1, hs⟩
      refine ⟨fun ip => ?_, fun i => ?_⟩
      · rcases hall ip with rfl | rfl
        · exact h0
        · exact h1
      · show ∑ p : Fin 2, x ⟨i, p⟩ = 1
        rw [Fin.sum_univ_two]; exact hs
  have v0 : ∀ (a b : ℝ), (if (0 : Fin 2) = 0 then a else b) = a := fun a b => by simp
  have v1 : ∀ (a b : ℝ), (if (1 : Fin 2) = 0 then a else b) = b := fun a b => by simp +decide
  have hτ0 : ∀ x : N.Flow, τ x ⟨(), 0⟩ = x ⟨(), 0⟩ := fun x => v0 _ 1
  have hτ1 : ∀ x : N.Flow, τ x ⟨(), 1⟩ = 1 := fun x => v1 (x ⟨(), 0⟩) 1
  have hg0 : g0 ⟨(), 0⟩ = 1 := v0 1 0
  have hg1 : g0 ⟨(), 1⟩ = 0 := v1 1 0
  have hpc : ∀ (t : ℝ) (x : N.Flow),
      Inst.pricedCost τ (N.single g0) (fun _ => t) x ⟨(), 0⟩ = x ⟨(), 0⟩ + t ∧
      Inst.pricedCost τ (N.single g0) (fun _ => t) x ⟨(), 1⟩ = 1 := by
    intro t x
    constructor
    · show τ x ⟨(), 0⟩ + ∑ _j : Unit, t * g0 ⟨(), 0⟩ = _
      rw [Fintype.sum_unique, hτ0 x, hg0]; ring
    · show τ x ⟨(), 1⟩ + ∑ _j : Unit, t * g0 ⟨(), 1⟩ = _
      rw [Fintype.sum_unique, hτ1 x, hg1]; ring
  have hG : ∀ x : N.Flow, N.G1 g0 x = x ⟨(), 0⟩ := by
    intro x
    show ∑ ip, g0 ip * x ip = _
    rw [hsum, hg0, hg1]; ring
  have hT : ∀ x : N.Flow, T x = x ⟨(), 0⟩ * x ⟨(), 0⟩ + x ⟨(), 1⟩ := by
    intro x
    show ∑ ip, τ x ip * x ip = _
    rw [hsum, hτ0 x, hτ1 x]; ring
  have hwe : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ x ∈ N.WE1 τ g0 t, x ⟨(), 0⟩ = 1 - t := by
    intro t ht0 ht1 x hx
    obtain ⟨h0, h1, hs⟩ := (hfeas x).1 hx.1
    obtain ⟨c0, c1⟩ := hpc t x
    have A : 0 < x ⟨(), 0⟩ → x ⟨(), 0⟩ + t ≤ 1 := by
      intro hp
      have := hx.2 () 0 1 hp
      change Inst.pricedCost τ (N.single g0) (fun _ => t) x ⟨(), 0⟩ ≤
        Inst.pricedCost τ (N.single g0) (fun _ => t) x ⟨(), 1⟩ at this
      rw [c0, c1] at this; exact this
    have B : 0 < x ⟨(), 1⟩ → 1 ≤ x ⟨(), 0⟩ + t := by
      intro hp
      have := hx.2 () 1 0 hp
      change Inst.pricedCost τ (N.single g0) (fun _ => t) x ⟨(), 1⟩ ≤
        Inst.pricedCost τ (N.single g0) (fun _ => t) x ⟨(), 0⟩ at this
      rw [c0, c1] at this; exact this
    rcases h0.lt_or_eq with hp0 | hp0
    · rcases h1.lt_or_eq with hp1 | hp1
      · linarith [A hp0, B hp1]
      · have := A hp0
        linarith
    · have := B (by linarith)
      linarith
  have hexist : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (N.WE1 τ g0 t).Nonempty := by
    intro t ht0 ht1
    let xw : N.Flow := fun ip => if (ip.2 : Fin 2) = 0 then 1 - t else t
    have hx0 : xw ⟨(), 0⟩ = 1 - t := v0 _ _
    have hx1 : xw ⟨(), 1⟩ = t := v1 _ _
    refine ⟨xw, (hfeas xw).2 ⟨by rw [hx0]; linarith, by rw [hx1]; exact ht0, by rw [hx0, hx1]; ring⟩,
      fun i p q hp => ?_⟩
    have hi : i = () := rfl
    subst hi
    obtain ⟨c0, c1⟩ := hpc t xw
    change Inst.pricedCost τ (N.single g0) (fun _ => t) xw ⟨(), p⟩ ≤
      Inst.pricedCost τ (N.single g0) (fun _ => t) xw ⟨(), q⟩
    have heq : ∀ r : Fin 2, Inst.pricedCost τ (N.single g0) (fun _ => t) xw ⟨(), r⟩ = 1 := by
      intro r
      fin_cases r
      · show Inst.pricedCost τ (N.single g0) (fun _ => t) xw ⟨(), 0⟩ = 1
        rw [c0, hx0]; ring
      · exact c1
    rw [heq p, heq q]
  have hval : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ∀ x ∈ N.WE1 τ g0 t,
      x ⟨(), 0⟩ = 1 - t ∧ N.G1 g0 x = 1 - t ∧ T x = 1 - t + t ^ 2 := by
    intro t ht0 ht1 x hx
    have e0 := hwe t ht0 ht1 x hx
    obtain ⟨_, _, hs⟩ := (hfeas x).1 hx.1
    have e1 : x ⟨(), 1⟩ = t := by linarith
    exact ⟨e0, by rw [hG, e0], by rw [hT, e0, e1]; ring⟩
  refine ⟨fun t ht0 ht1 => ⟨hexist t ht0 ht1, hval t ht0 ht1⟩, ?_, ?_⟩
  · intro t ht0 ht1 x hx x₀ hx₀
    obtain ⟨_, a2, a3⟩ := hval t ht0.le ht1.le x hx
    obtain ⟨_, b2, b3⟩ := hval 0 le_rfl zero_le_one x₀ hx₀
    rw [a2, b2, a3, b3]
    constructor
    · linarith
    · nlinarith
  · intro x hx y hy
    obtain ⟨_, _, a3⟩ := hval (1 / 2) (by norm_num) (by norm_num) x hx
    obtain ⟨h0, h1, hs⟩ := (hfeas y).1 hy
    rw [a3, hT]
    have : y ⟨(), 1⟩ = 1 - y ⟨(), 0⟩ := by linarith
    rw [this]
    nlinarith [sq_nonneg (y ⟨(), 0⟩ - 1 / 2)]
