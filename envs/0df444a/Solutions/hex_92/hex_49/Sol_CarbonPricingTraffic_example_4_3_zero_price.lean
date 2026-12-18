-- Prove2me | solution 1 for CarbonPricingTraffic.example_4_3_zero_price
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:22:51.364023+00:00
-- url     : https://prove2.me/submissions/2e004202-8622-4390-8ad5-72632380c60d

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

open CarbonPricingTraffic in
theorem solution :
    let N : Inst := { I := Unit, P := fun _ => Fin 3, d := fun _ => 2, d_pos := fun _ => two_pos }
    -- paths: 0 = upper (s,v,t), 1 = lower (s,w,t), 2 = zig-zag (s,v,w,t)
    let xsv : N.Flow → ℝ := fun x => x ⟨(), 0⟩ + x ⟨(), 2⟩
    let xwt : N.Flow → ℝ := fun x => x ⟨(), 1⟩ + x ⟨(), 2⟩
    let τ : N.Flow → N.Flow := fun _ ip => if (ip.2 : Fin 3) = 2 then 1 / 4 else 0
    let g : Unit → N.Flow → N.Flow := fun _ x ip =>
      if (ip.2 : Fin 3) = 0 then xsv x + 5 / 2 else
        if (ip.2 : Fin 3) = 1 then 5 / 2 + xwt x else xsv x + xwt x
    N.WE τ g (fun _ => 0) = {x | x ∈ N.feasible ∧ x ⟨(), 2⟩ = 0} ∧
      Inst.totalExt g () '' N.WE τ g (fun _ => 0) = Set.Icc 7 9 := by
  intro N xsv xwt τ g
  have hsum : ∀ f : N.Path → ℝ, ∑ ip, f ip = f ⟨(), 0⟩ + f ⟨(), 1⟩ + f ⟨(), 2⟩ := by
    intro f
    rw [Fintype.sum_sigma, Fintype.sum_unique]
    exact Fin.sum_univ_three (fun p => f ⟨default, p⟩)
  obtain ⟨f01, f02, f10, f12, f20, f21⟩ : ((0 : Fin 3) ≠ 1) ∧ ((0 : Fin 3) ≠ 2) ∧ ((1 : Fin 3) ≠ 0) ∧
      ((1 : Fin 3) ≠ 2) ∧ ((2 : Fin 3) ≠ 0) ∧ ((2 : Fin 3) ≠ 1) := by decide
  have hG : ∀ x : N.Flow, Inst.totalExt g () x =
      xsv x ^ 2 + xwt x ^ 2 + 5 / 2 * (x ⟨(), 0⟩ + x ⟨(), 1⟩) := by
    intro x
    simp only [Inst.totalExt]
    rw [hsum]
    simp [g, xsv, xwt, f10, f20, f21]
    ring
  have hfeas : ∀ x ∈ N.feasible, x ⟨(), 0⟩ + x ⟨(), 1⟩ + x ⟨(), 2⟩ = 2 := by
    intro x hx
    have := hx.2 ()
    rw [Fin.sum_univ_three] at this
    exact this
  have hcost : ∀ x : N.Flow, ∀ ip : N.Path,
      Inst.pricedCost τ g (fun _ => 0) x ip = if (ip.2 : Fin 3) = 2 then 1 / 4 else 0 := by
    intro x ip
    simp [Inst.pricedCost, τ]
  have hWE : N.WE τ g (fun _ => 0) = {x | x ∈ N.feasible ∧ x ⟨(), 2⟩ = 0} := by
    ext x
    constructor
    · intro hx
      refine ⟨hx.1, ?_⟩
      by_contra hne
      have hpos : 0 < x ⟨(), 2⟩ := lt_of_le_of_ne (hx.1.1 ⟨(), 2⟩) (Ne.symm hne)
      have := hx.2 () 2 0 hpos
      rw [hcost, hcost] at this
      simp [f02] at this
      norm_num at this
    · rintro ⟨hxF, hx2⟩
      refine ⟨hxF, fun i p q hp => ?_⟩
      rw [hcost, hcost]
      have hp2 : (p : Fin 3) ≠ 2 := by
        intro h
        have : x ⟨i, p⟩ = x ⟨(), 2⟩ := by
          have hi : i = () := rfl
          subst hi; rw [h]
        linarith
      rw [if_neg hp2]
      split_ifs <;> norm_num
  refine ⟨hWE, ?_⟩
  rw [hWE]
  ext v
  constructor
  · rintro ⟨x, ⟨hxF, hx2⟩, rfl⟩
    rw [hG]
    have h := hfeas x hxF
    have h0 := hxF.1 ⟨(), 0⟩
    have h1 := hxF.1 ⟨(), 1⟩
    simp only [xsv, xwt, hx2, add_zero]
    have hb : x ⟨(), 1⟩ = 2 - x ⟨(), 0⟩ := by linarith
    have h1' : 0 ≤ 2 - x ⟨(), 0⟩ := by linarith
    rw [hb]
    constructor <;> nlinarith [sq_nonneg (x ⟨(), 0⟩ - 1), mul_nonneg h0 h1']
  · rintro ⟨h7, h9⟩
    set a : ℝ := 1 + Real.sqrt ((v - 7) / 2) with ha
    have hs0 : 0 ≤ Real.sqrt ((v - 7) / 2) := Real.sqrt_nonneg _
    have hs1 : Real.sqrt ((v - 7) / 2) ≤ 1 := by
      rw [Real.sqrt_le_one]; linarith
    have hsq : Real.sqrt ((v - 7) / 2) ^ 2 = (v - 7) / 2 := Real.sq_sqrt (by linarith)
    let x : N.Flow := fun ip => if (ip.2 : Fin 3) = 0 then a else
      if (ip.2 : Fin 3) = 1 then 2 - a else 0
    refine ⟨x, ⟨⟨fun ip => ?_, fun i => ?_⟩, ?_⟩, ?_⟩
    · simp only [x]; split_ifs <;> linarith
    · rw [Fin.sum_univ_three]; simp [x, f10, f20, f21]; rfl
    · simp [x, f20, f21]
    · rw [hG]
      simp only [xsv, xwt, x, f10, f20, f21, if_true, if_false]
      simp
      nlinarith
