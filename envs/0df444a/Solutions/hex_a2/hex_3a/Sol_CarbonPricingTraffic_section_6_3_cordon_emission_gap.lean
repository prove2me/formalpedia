-- Prove2me | solution 1 for CarbonPricingTraffic.section_6_3_cordon_emission_gap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:21:25.00178+00:00
-- url     : https://prove2.me/submissions/88d55ce5-f0b4-46d3-b87a-e5c422f3781f

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun _ ip => if (ip.2 : Fin 2) = 0 then 0 else 1
    let cord : N.Path → ℝ := fun _ => 1
    let emC : N.Path → ℝ := fun ip => if (ip.2 : Fin 2) = 0 then 2 else 1
    (∀ t : ℝ, (N.WE1 τ cord t).Nonempty ∧ ∀ x ∈ N.WE1 τ cord t, N.G1 emC x = 2) ∧
      (∃ y ∈ N.feasible, N.G1 emC y = 1) ∧ (∀ y ∈ N.feasible, 1 ≤ N.G1 emC y) ∧
      ∀ t : ℝ, 1 < t → ∀ x ∈ N.WE1 τ emC t, N.G1 emC x = 1 := by
  intro N τ cord emC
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
  have hτ0 : ∀ x : N.Flow, τ x ⟨(), 0⟩ = 0 := fun x => v0 0 1
  have hτ1 : ∀ x : N.Flow, τ x ⟨(), 1⟩ = 1 := fun x => v1 0 1
  have he0 : emC ⟨(), 0⟩ = 2 := v0 2 1
  have he1 : emC ⟨(), 1⟩ = 1 := v1 2 1
  have hpc : ∀ (g : N.Path → ℝ) (t : ℝ) (x : N.Flow),
      Inst.pricedCost τ (N.single g) (fun _ => t) x ⟨(), 0⟩ = t * g ⟨(), 0⟩ ∧
      Inst.pricedCost τ (N.single g) (fun _ => t) x ⟨(), 1⟩ = 1 + t * g ⟨(), 1⟩ := by
    intro g t x
    constructor
    · show τ x ⟨(), 0⟩ + ∑ _j : Unit, t * g ⟨(), 0⟩ = _
      rw [Fintype.sum_unique, hτ0 x]; ring
    · show τ x ⟨(), 1⟩ + ∑ _j : Unit, t * g ⟨(), 1⟩ = _
      rw [Fintype.sum_unique, hτ1 x]
  have hG : ∀ x : N.Flow, N.G1 emC x = 2 * x ⟨(), 0⟩ + x ⟨(), 1⟩ := by
    intro x
    show ∑ ip, emC ip * x ip = _
    rw [hsum, he0, he1]; ring
  have hc : cord ⟨(), 0⟩ = 1 ∧ cord ⟨(), 1⟩ = 1 := ⟨rfl, rfl⟩
  refine ⟨fun t => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · let xw : N.Flow := fun ip => if (ip.2 : Fin 2) = 0 then 1 else 0
    have hxw0 : xw ⟨(), 0⟩ = 1 := v0 1 0
    have hxw1 : xw ⟨(), 1⟩ = 0 := v1 1 0
    refine ⟨xw, (hfeas xw).2 ⟨by rw [hxw0]; norm_num, by rw [hxw1], by rw [hxw0, hxw1]; norm_num⟩,
      fun i p q hp => ?_⟩
    have hi : i = () := rfl
    subst hi
    obtain ⟨c0, c1⟩ := hpc cord t xw
    rw [hc.1] at c0
    rw [hc.2] at c1
    change Inst.pricedCost τ (N.single cord) (fun _ => t) xw ⟨(), p⟩ ≤
      Inst.pricedCost τ (N.single cord) (fun _ => t) xw ⟨(), q⟩
    have hp' : p = 0 := by
      fin_cases p
      · rfl
      · exfalso; change 0 < xw ⟨(), 1⟩ at hp; rw [hxw1] at hp; exact lt_irrefl _ hp
    subst hp'
    fin_cases q
    · exact le_rfl
    · change Inst.pricedCost τ (N.single cord) (fun _ => t) xw ⟨(), 0⟩ ≤
        Inst.pricedCost τ (N.single cord) (fun _ => t) xw ⟨(), 1⟩
      rw [c0, c1]; linarith
  · intro x hx
    obtain ⟨h0, h1, hs⟩ := (hfeas x).1 hx.1
    obtain ⟨c0, c1⟩ := hpc cord t x
    rw [hc.1] at c0
    rw [hc.2] at c1
    have hx1 : x ⟨(), 1⟩ = 0 := by
      by_contra hne
      have := hx.2 () 1 0 (lt_of_le_of_ne h1 (Ne.symm hne))
      change Inst.pricedCost τ (N.single cord) (fun _ => t) x ⟨(), 1⟩ ≤
        Inst.pricedCost τ (N.single cord) (fun _ => t) x ⟨(), 0⟩ at this
      rw [c0, c1] at this
      linarith
    rw [hG, hx1]; linarith
  · let yw : N.Flow := fun ip => if (ip.2 : Fin 2) = 0 then 0 else 1
    have hy0 : yw ⟨(), 0⟩ = 0 := v0 0 1
    have hy1 : yw ⟨(), 1⟩ = 1 := v1 0 1
    exact ⟨yw, (hfeas yw).2 ⟨by rw [hy0], by rw [hy1]; norm_num, by rw [hy0, hy1]; norm_num⟩,
      by rw [hG, hy0, hy1]; norm_num⟩
  · intro y hy
    obtain ⟨h0, h1, hs⟩ := (hfeas y).1 hy
    rw [hG]; linarith
  · intro t ht x hx
    obtain ⟨h0, h1, hs⟩ := (hfeas x).1 hx.1
    obtain ⟨c0, c1⟩ := hpc emC t x
    rw [he0] at c0
    rw [he1] at c1
    have hx0 : x ⟨(), 0⟩ = 0 := by
      by_contra hne
      have := hx.2 () 0 1 (lt_of_le_of_ne h0 (Ne.symm hne))
      change Inst.pricedCost τ (N.single emC) (fun _ => t) x ⟨(), 0⟩ ≤
        Inst.pricedCost τ (N.single emC) (fun _ => t) x ⟨(), 1⟩ at this
      rw [c0, c1] at this
      linarith
    rw [hG, hx0]; linarith
