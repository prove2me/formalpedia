-- Prove2me | solution 1 for CarbonPricingTraffic.section_6_2_two_roads_optimal_carbon_price
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T16:51:18.652046+00:00
-- url     : https://prove2.me/submissions/4d768152-2c06-446b-b6f2-36c65f5546a7

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_f1.hex_da.Thm_CarbonPricingTraffic_section_5_2_two_roads_minimal_price

open CarbonPricingTraffic in
theorem solution (a₁ a₂ b₁ b₂ g₁ g₂ D σ : ℝ) (ha₁ : 0 < a₁)
    (ha₂ : 0 < a₂) (hg : g₂ < g₁) (hD : 0 < D) :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => D, d_pos := fun _ => hD }
    let τ : N.Flow → N.Flow := fun x ip =>
      if (ip.2 : Fin 2) = 0 then a₁ * x ⟨(), 0⟩ + b₁ else a₂ * x ⟨(), 1⟩ + b₂
    let g0 : N.Path → ℝ := fun ip => if (ip.2 : Fin 2) = 0 then g₁ else g₂
    let T : N.Flow → ℝ := fun x => ∑ ip, τ x ip * x ip
    (N.WE1 τ g0 (σ / 2 + (b₂ - b₁) / (2 * (g₁ - g₂)))).Nonempty ∧
    ∀ x ∈ N.WE1 τ g0 (σ / 2 + (b₂ - b₁) / (2 * (g₁ - g₂))), ∀ y ∈ N.feasible,
      T x + σ * N.G1 g0 x ≤ T y + σ * N.G1 g0 y := by
  intro N τ g0 T
  obtain ⟨hcurve, -⟩ :=
    CarbonPricingTraffic.section_5_2_two_roads_minimal_price a₁ a₂ b₁ b₂ g₁ g₂ D ha₁ ha₂ hg hD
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
      x ⟨(), 0⟩ + x ⟨(), 1⟩ = D := by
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
      · show ∑ p : Fin 2, x ⟨i, p⟩ = D
        rw [Fin.sum_univ_two]; exact hs
  have v0 : ∀ (a b : ℝ), (if (0 : Fin 2) = 0 then a else b) = a := fun a b => by simp
  have v1 : ∀ (a b : ℝ), (if (1 : Fin 2) = 0 then a else b) = b := fun a b => by simp +decide
  have hG : ∀ x : N.Flow, x ∈ N.feasible →
      N.G1 g0 x = g₂ * D + (g₁ - g₂) * x ⟨(), 0⟩ := by
    intro x hx
    obtain ⟨_, _, hs⟩ := (hfeas x).1 hx
    show ∑ ip, g0 ip * x ip = _
    rw [hsum]
    show (if (0 : Fin 2) = 0 then g₁ else g₂) * x ⟨(), 0⟩ +
      (if (1 : Fin 2) = 0 then g₁ else g₂) * x ⟨(), 1⟩ = _
    rw [v0, v1]
    have : x ⟨(), 1⟩ = D - x ⟨(), 0⟩ := by linarith
    rw [this]; ring
  have hA : 0 < a₁ + a₂ := by linarith
  have hΔ : 0 < g₁ - g₂ := by linarith
  set lo := σ / 2 + (b₂ - b₁) / (2 * (g₁ - g₂)) with hlo
  set xs := (b₂ - b₁ + 2 * a₂ * D - σ * (g₁ - g₂)) / (2 * (a₁ + a₂)) with hxs
  have hK : (b₂ - b₁ + a₂ * D - lo * (g₁ - g₂)) / (a₁ + a₂) = xs := by
    rw [hlo, hxs]; field_simp; ring
  -- the social cost along the segment
  set S : ℝ → ℝ := fun u => (a₁ * u + b₁) * u + (a₂ * (D - u) + b₂) * (D - u) +
    σ * (g₂ * D + (g₁ - g₂) * u) with hS
  have hSy : ∀ y ∈ N.feasible, T y + σ * N.G1 g0 y = S (y ⟨(), 0⟩) := by
    intro y hy
    obtain ⟨_, _, hs⟩ := (hfeas y).1 hy
    rw [hG y hy]
    have e1 : y ⟨(), 1⟩ = D - y ⟨(), 0⟩ := by linarith
    show ∑ ip, τ y ip * y ip + _ = _
    rw [hsum]
    show (if (0 : Fin 2) = 0 then a₁ * y ⟨(), 0⟩ + b₁ else a₂ * y ⟨(), 1⟩ + b₂) * y ⟨(), 0⟩ +
      (if (1 : Fin 2) = 0 then a₁ * y ⟨(), 0⟩ + b₁ else a₂ * y ⟨(), 1⟩ + b₂) * y ⟨(), 1⟩ + _ = _
    rw [v0, v1, e1]
  have hquad : ∀ u v : ℝ, S u - S v = (a₁ + a₂) * ((u - xs) ^ 2 - (v - xs) ^ 2) := by
    intro u v
    rw [hS, hxs]
    field_simp
    ring
  have hfeasl : ∀ y ∈ N.feasible, 0 ≤ y ⟨(), 0⟩ ∧ y ⟨(), 0⟩ ≤ D := by
    intro y hy
    obtain ⟨h0, h1, hs⟩ := (hfeas y).1 hy
    exact ⟨h0, by linarith⟩
  refine ⟨(hcurve lo).1, fun x hx y hy => ?_⟩
  rw [hSy x hx.1, hSy y hy]
  have hx0 := (hcurve lo).2 x hx
  rw [hK] at hx0
  obtain ⟨hy0, hyD⟩ := hfeasl y hy
  have hd := hquad (y ⟨(), 0⟩) (x ⟨(), 0⟩)
  have key : (x ⟨(), 0⟩ - xs) ^ 2 ≤ (y ⟨(), 0⟩ - xs) ^ 2 := by
    rw [hx0]
    rcases le_total xs D with h1 | h1
    · rw [min_eq_right h1]
      rcases le_total 0 xs with h2 | h2
      · rw [max_eq_right h2, sub_self]; nlinarith [sq_nonneg (y ⟨(), 0⟩ - xs)]
      · rw [max_eq_left h2]; nlinarith
    · rw [min_eq_left h1, max_eq_right hD.le]; nlinarith
  have := mul_le_mul_of_nonneg_left key hA.le
  linarith
