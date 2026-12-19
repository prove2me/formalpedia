-- Prove2me | solution 1 for CarbonPricingTraffic.section_5_3_two_roads_market_price
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T16:40:34.838853+00:00
-- url     : https://prove2.me/submissions/842fefe9-0de3-46d3-8526-32e5f3c72e8e

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_72.hex_da.Def_CarbonPricingTraffic_CreditScheme
import Theorems.hex_f1.hex_da.Thm_CarbonPricingTraffic_section_5_2_two_roads_minimal_price

open CarbonPricingTraffic in
theorem solution (a₁ a₂ b₁ b₂ g₁ g₂ D : ℝ) (ha₁ : 0 < a₁)
    (ha₂ : 0 < a₂) (hg : g₂ < g₁) (hD : 0 < D) :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => D, d_pos := fun _ => hD }
    let τ : N.Flow → N.Flow := fun x ip =>
      if (ip.2 : Fin 2) = 0 then a₁ * x ⟨(), 0⟩ + b₁ else a₂ * x ⟨(), 1⟩ + b₂
    let g0 : N.Path → ℝ := fun ip => if (ip.2 : Fin 2) = 0 then g₁ else g₂
    ∀ B : ℝ, g₂ * D < B → B < g₁ * D →
      {t : ℝ | N.IsMarketEqPrice τ g0 B t} =
        {max 0 ((b₂ - b₁ + a₂ * D - (a₁ + a₂) * ((B - g₂ * D) / (g₁ - g₂))) / (g₁ - g₂))} := by
  intro N τ g0 B hB1 hB2
  obtain ⟨hcurve, hleast⟩ :=
    CarbonPricingTraffic.section_5_2_two_roads_minimal_price a₁ a₂ b₁ b₂ g₁ g₂ D ha₁ ha₂ hg hD
  have hL := hleast B hB1.le hB2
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
  set s := (B - g₂ * D) / (g₁ - g₂) with hsdef
  have hs0 : 0 < s := div_pos (by linarith) hΔ
  have hsD : s < D := by rw [hsdef, div_lt_iff₀ hΔ]; nlinarith
  have hclip : ∀ y : ℝ, max 0 (min D y) = s → y = s := by
    intro y h
    rcases le_total y D with h1 | h1
    · rw [min_eq_right h1] at h
      rcases le_total 0 y with h2 | h2
      · rwa [max_eq_right h2] at h
      · rw [max_eq_left h2] at h; linarith
    · rw [min_eq_left h1, max_eq_right hD.le] at h; linarith
  have hclip' : ∀ y : ℝ, y = s → max 0 (min D y) = s := by
    intro y h
    rw [h, min_eq_right hsD.le, max_eq_right hs0.le]
  set t0 := (b₂ - b₁ + a₂ * D - (a₁ + a₂) * s) / (g₁ - g₂) with ht0def
  -- the price at which the clipped equilibrium share equals `s`
  have hkey : ∀ t : ℝ, (b₂ - b₁ + a₂ * D - t * (g₁ - g₂)) / (a₁ + a₂) = s ↔ t = t0 := by
    intro t
    rw [div_eq_iff hA.ne', ht0def, eq_div_iff hΔ.ne']
    constructor <;> intro h <;> linarith
  have hGs : ∀ x ∈ N.feasible, N.G1 g0 x = B ↔ x ⟨(), 0⟩ = s := by
    intro x hx
    rw [hG x hx, hsdef, eq_div_iff hΔ.ne']
    constructor <;> intro h <;> linarith
  ext t
  simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, ht, hx, hGB, hcs⟩
    refine le_antisymm ?_ (hL.2 ⟨ht, x, hx, hGB⟩)
    rcases ht.lt_or_eq with htp | htz
    · have hGeq : N.G1 g0 x = B := by
        rcases mul_eq_zero.1 hcs with h | h
        · linarith
        · linarith
      have hx0 := (hGs x hx.1).1 hGeq
      rw [hcurve t |>.2 x hx] at hx0
      have := (hkey t).1 (hclip _ hx0)
      rw [this]; exact le_max_right _ _
    · rw [← htz]; exact le_max_left _ _
  · rintro rfl
    obtain ⟨hl0, x, hx, hGB⟩ := hL.1
    refine ⟨x, hl0, hx, hGB, ?_⟩
    rcases hl0.lt_or_eq with hp | hz
    · have heq : max 0 t0 = t0 := by
        rcases le_total 0 t0 with h | h
        · exact max_eq_right h
        · rw [max_eq_left h] at hp; exact absurd hp (lt_irrefl 0)
      have hx0 := (hcurve (max 0 t0)).2 x hx
      rw [heq] at hx0
      have : x ⟨(), 0⟩ = s := by rw [hx0]; exact hclip' _ ((hkey t0).2 rfl)
      rw [(hGs x hx.1).2 this]; ring
    · rw [← hz]; ring
