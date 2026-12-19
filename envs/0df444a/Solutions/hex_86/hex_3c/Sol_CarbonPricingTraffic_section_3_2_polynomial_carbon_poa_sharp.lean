-- Prove2me | solution 1 for CarbonPricingTraffic.section_3_2_polynomial_carbon_poa_sharp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T12:46:40.043576+00:00
-- url     : https://prove2.me/submissions/28f79a03-e13c-47fb-963d-bbe231dce1dc

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials

open CarbonPricingTraffic in
theorem solution (d : ℕ) (hd : 1 ≤ d) (σ : ℝ) (hσ : 0 < σ) :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun x ip => if (ip.2 : Fin 2) = 0 then σ * x ⟨(), 0⟩ ^ d else 0
    let g0 : N.Path → ℝ := fun ip => if (ip.2 : Fin 2) = 0 then 0 else 1
    let S : N.Flow → ℝ := fun x => ∑ ip, τ x ip * x ip + σ * N.G1 g0 x
    (N.WE1 τ g0 σ).Nonempty ∧ (∀ x ∈ N.WE1 τ g0 σ, S x = σ) ∧
      ∃ y ∈ N.feasible, S y = (1 - betaFn d) * σ ∧
        ∀ x ∈ N.WE1 τ g0 σ, S x = 1 / (1 - betaFn d) * S y := by
  intro N τ g0 S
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
  have hτ0 : ∀ x : N.Flow, τ x ⟨(), 0⟩ = σ * x ⟨(), 0⟩ ^ d := fun x => v0 _ 0
  have hτ1 : ∀ x : N.Flow, τ x ⟨(), 1⟩ = 0 := fun x => v1 (σ * x ⟨(), 0⟩ ^ d) 0
  have hg0 : g0 ⟨(), 0⟩ = 0 := v0 0 1
  have hg1 : g0 ⟨(), 1⟩ = 1 := v1 0 1
  have hpc : ∀ x : N.Flow,
      Inst.pricedCost τ (N.single g0) (fun _ => σ) x ⟨(), 0⟩ = σ * x ⟨(), 0⟩ ^ d ∧
      Inst.pricedCost τ (N.single g0) (fun _ => σ) x ⟨(), 1⟩ = σ := by
    intro x
    constructor
    · show τ x ⟨(), 0⟩ + ∑ _j : Unit, σ * g0 ⟨(), 0⟩ = σ * x ⟨(), 0⟩ ^ d
      rw [Fintype.sum_unique, hτ0 x, hg0]; ring
    · show τ x ⟨(), 1⟩ + ∑ _j : Unit, σ * g0 ⟨(), 1⟩ = σ
      rw [Fintype.sum_unique, hτ1 x, hg1]; ring
  have hG : ∀ x : N.Flow, N.G1 g0 x = x ⟨(), 1⟩ := by
    intro x
    show ∑ ip, g0 ip * x ip = _
    rw [hsum, hg0, hg1]; ring
  have hS : ∀ x : N.Flow, S x = σ * x ⟨(), 0⟩ ^ d * x ⟨(), 0⟩ + σ * x ⟨(), 1⟩ := by
    intro x
    show ∑ ip, τ x ip * x ip + σ * N.G1 g0 x = _
    rw [hsum, hτ0 x, hτ1 x, hG]; ring
  have hwe : ∀ x ∈ N.WE1 τ g0 σ, x ⟨(), 0⟩ = 1 ∧ x ⟨(), 1⟩ = 0 := by
    intro x hx
    obtain ⟨h0, h1, hs⟩ := (hfeas x).1 hx.1
    obtain ⟨c0, c1⟩ := hpc x
    have hx1 : x ⟨(), 1⟩ = 0 := by
      by_contra hne
      have hpos : 0 < x ⟨(), 1⟩ := lt_of_le_of_ne h1 (Ne.symm hne)
      have := hx.2 () 1 0 hpos
      change Inst.pricedCost τ (N.single g0) (fun _ => σ) x ⟨(), 1⟩ ≤
        Inst.pricedCost τ (N.single g0) (fun _ => σ) x ⟨(), 0⟩ at this
      rw [c0, c1] at this
      have hlt : x ⟨(), 0⟩ < 1 := by linarith
      have hpow : x ⟨(), 0⟩ ^ d < 1 := pow_lt_one₀ h0 hlt (by omega)
      nlinarith
    exact ⟨by linarith, hx1⟩
  -- the constant β(d)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hd1 : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  set s : ℝ := ((d : ℝ) + 1) ^ (-(1 / (d : ℝ))) with hsdef
  have hs0 : 0 < s := Real.rpow_pos_of_pos hd1 _
  have hs1 : s ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith)
    (by have : 0 ≤ 1 / (d : ℝ) := by positivity
        linarith)
  have hsd : s ^ d = 1 / ((d : ℝ) + 1) := by
    rw [hsdef, ← Real.rpow_natCast, ← Real.rpow_mul hd1.le]
    have : -(1 / (d : ℝ)) * (d : ℝ) = -1 := by field_simp
    rw [this, Real.rpow_neg_one, one_div]
  have hbeta : betaFn (d : ℝ) = (d : ℝ) / ((d : ℝ) + 1) * s := by
    have hne : (d : ℝ) ≠ 0 := hd0.ne'
    simp only [betaFn, hne, if_false]
    have e1 : ((d : ℝ) + 1) ^ (((d : ℝ) + 1) / (d : ℝ)) = ((d : ℝ) + 1) * ((d : ℝ) + 1) ^ (1 / (d : ℝ)) := by
      rw [show ((d : ℝ) + 1) / (d : ℝ) = 1 + 1 / (d : ℝ) by field_simp, Real.rpow_add hd1, Real.rpow_one]
    have e2 : s = (((d : ℝ) + 1) ^ (1 / (d : ℝ)))⁻¹ := by
      rw [hsdef, Real.rpow_neg hd1.le]
    rw [e1, e2]
    have hp : 0 < ((d : ℝ) + 1) ^ (1 / (d : ℝ)) := Real.rpow_pos_of_pos hd1 _
    field_simp
  have hβ1 : betaFn (d : ℝ) < 1 := by
    rw [hbeta]
    have hq : (d : ℝ) / ((d : ℝ) + 1) < 1 := by rw [div_lt_one hd1]; linarith
    have hq0 : 0 ≤ (d : ℝ) / ((d : ℝ) + 1) := by positivity
    nlinarith
  let xw : N.Flow := fun ip => if (ip.2 : Fin 2) = 0 then 1 else 0
  have hxw0 : xw ⟨(), 0⟩ = 1 := v0 1 0
  have hxw1 : xw ⟨(), 1⟩ = 0 := v1 1 0
  let yh : N.Flow := fun ip => if (ip.2 : Fin 2) = 0 then s else 1 - s
  have hy0 : yh ⟨(), 0⟩ = s := v0 s (1 - s)
  have hy1 : yh ⟨(), 1⟩ = 1 - s := v1 s (1 - s)
  have hyf : yh ∈ N.feasible :=
    (hfeas yh).2 ⟨by rw [hy0]; exact hs0.le, by rw [hy1]; linarith, by rw [hy0, hy1]; ring⟩
  have hSy : S yh = (1 - betaFn d) * σ := by
    rw [hS, hy0, hy1, hsd, hbeta]
    field_simp
    ring
  have hSx : ∀ x ∈ N.WE1 τ g0 σ, S x = σ := by
    intro x hx
    obtain ⟨e0, e1⟩ := hwe x hx
    rw [hS, e0, e1]; simp
  refine ⟨⟨xw, (hfeas xw).2 ⟨by rw [hxw0]; norm_num, by rw [hxw1], by rw [hxw0, hxw1]; norm_num⟩,
    fun i p q hp => ?_⟩, hSx, yh, hyf, hSy, fun x hx => ?_⟩
  · have hi : i = () := rfl
    subst hi
    obtain ⟨c0, c1⟩ := hpc xw
    change Inst.pricedCost τ (N.single g0) (fun _ => σ) xw ⟨(), p⟩ ≤
      Inst.pricedCost τ (N.single g0) (fun _ => σ) xw ⟨(), q⟩
    have hp' : p = 0 := by
      fin_cases p
      · rfl
      · exfalso; change 0 < xw ⟨(), 1⟩ at hp; rw [hxw1] at hp; exact lt_irrefl _ hp
    subst hp'
    fin_cases q
    · exact le_rfl
    · change Inst.pricedCost τ (N.single g0) (fun _ => σ) xw ⟨(), 0⟩ ≤
        Inst.pricedCost τ (N.single g0) (fun _ => σ) xw ⟨(), 1⟩
      rw [c0, c1, hxw0]; simp
  · rw [hSx x hx, hSy]
    have : (1 - betaFn (d : ℝ)) ≠ 0 := by linarith
    field_simp
