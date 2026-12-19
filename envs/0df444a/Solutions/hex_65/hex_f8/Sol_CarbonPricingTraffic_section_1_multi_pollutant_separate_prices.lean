-- Prove2me | solution 1 for CarbonPricingTraffic.section_1_multi_pollutant_separate_prices
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:36:28.568615+00:00
-- url     : https://prove2.me/submissions/cc4d61ea-97f6-4c3e-b62a-66297df9616b

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun _ ip => if ip.2 = 0 then 0 else 1
    let g : Fin 2 → N.Flow → N.Flow := fun j _ ip => if ip.2 = j then 1 else 0
    let B : Fin 2 → ℝ := fun _ => 1 / 2
    (∃ x ∈ N.WE τ g (fun j => if j = 0 then 1 else 0), N.Respects g B x) ∧
    ∀ w : Fin 2 → ℝ, (∀ j, 0 ≤ w j) →
      ((∃ l : ℝ, 0 ≤ l ∧ ∃ x ∈ N.WE τ g (fun j => l * w j), N.Respects g B x) ↔ w 1 < w 0) := by
  intro N τ g B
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
  -- priced costs for an arbitrary price vector
  have c0 : ∀ (pr : Fin 2 → ℝ) (x : N.Flow), Inst.pricedCost τ g pr x ⟨(), 0⟩ = pr 0 := by
    intro pr x
    simp only [Inst.pricedCost, Fin.sum_univ_two]
    show (if (0 : Fin 2) = 0 then (0 : ℝ) else 1) +
      (pr 0 * (if (0 : Fin 2) = 0 then 1 else 0) + pr 1 * (if (0 : Fin 2) = 1 then 1 else 0)) = _
    simp
  have c1 : ∀ (pr : Fin 2 → ℝ) (x : N.Flow), Inst.pricedCost τ g pr x ⟨(), 1⟩ = 1 + pr 1 := by
    intro pr x
    simp only [Inst.pricedCost, Fin.sum_univ_two]
    show (if (1 : Fin 2) = 0 then (0 : ℝ) else 1) +
      (pr 0 * (if (1 : Fin 2) = 0 then 1 else 0) + pr 1 * (if (1 : Fin 2) = 1 then 1 else 0)) = _
    simp
  have hG : ∀ (j : Fin 2) (x : N.Flow), Inst.totalExt g j x = x ⟨(), j⟩ := by
    intro j x
    show ∑ ip, (if ip.2 = j then (1 : ℝ) else 0) * x ip = _
    rw [hsum]
    fin_cases j <;> simp
  -- an equilibrium respecting both budgets is the even split
  have hsplit : ∀ x : N.Flow, x ∈ N.feasible → N.Respects g B x →
      x ⟨(), 0⟩ = 1 / 2 ∧ x ⟨(), 1⟩ = 1 / 2 := by
    intro x ⟨_, hd⟩ hR
    have hs : x ⟨(), 0⟩ + x ⟨(), 1⟩ = 1 := by
      have := hd (); rw [Fin.sum_univ_two] at this; exact this
    have r0 := hR 0
    have r1 := hR 1
    rw [hG] at r0 r1
    change x ⟨(), 0⟩ ≤ 1 / 2 at r0
    change x ⟨(), 1⟩ ≤ 1 / 2 at r1
    constructor <;> linarith
  -- the even split as a flow
  let xh : N.Flow := fun _ => 1 / 2
  have hxf : xh ∈ N.feasible := by
    refine ⟨fun _ => by norm_num [xh], fun i => ?_⟩
    show ∑ p : Fin 2, (1 / 2 : ℝ) = 1
    rw [Fin.sum_univ_two]; norm_num
  have hxR : N.Respects g B xh := by
    intro j; rw [hG]
  -- the even split is an equilibrium iff the two priced costs agree
  have hWE : ∀ pr : Fin 2 → ℝ, pr 0 = 1 + pr 1 → xh ∈ N.WE τ g pr := by
    intro pr hpr
    refine ⟨hxf, fun i p q _ => ?_⟩
    change Inst.pricedCost τ g pr xh ⟨i, p⟩ ≤ Inst.pricedCost τ g pr xh ⟨i, q⟩
    rcases hall ⟨i, p⟩ with h | h <;> rcases hall ⟨i, q⟩ with h' | h' <;> rw [h, h'] <;>
      simp only [c0, c1] <;> linarith
  refine ⟨⟨xh, hWE _ (by simp), hxR⟩, fun w hw => ⟨?_, fun hlt => ?_⟩⟩
  · rintro ⟨l, hl, x, ⟨hf, hwar⟩, hR⟩
    obtain ⟨e0, e1⟩ := hsplit x hf hR
    have h01 := hwar () 0 1 (by rw [e0]; norm_num)
    have h10 := hwar () 1 0 (by rw [e1]; norm_num)
    rw [c0, c1] at h01
    rw [c0, c1] at h10
    have heq : l * w 0 = 1 + l * w 1 := le_antisymm h01 h10
    by_contra hge
    push Not at hge
    have : l * w 0 ≤ l * w 1 := mul_le_mul_of_nonneg_left hge hl
    linarith
  · refine ⟨1 / (w 0 - w 1), div_nonneg zero_le_one (by linarith), xh, hWE _ ?_, hxR⟩
    have hne : w 0 - w 1 ≠ 0 := by linarith
    field_simp
    ring
