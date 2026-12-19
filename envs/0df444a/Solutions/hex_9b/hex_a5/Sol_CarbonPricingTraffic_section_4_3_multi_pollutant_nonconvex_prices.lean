-- Prove2me | solution 1 for CarbonPricingTraffic.section_4_3_multi_pollutant_nonconvex_prices
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:05:28.779717+00:00
-- url     : https://prove2.me/submissions/818205a9-2c64-4f4b-b3e2-c2decfb01946

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution :
    let N : Inst := { I := Unit, P := fun _ => Fin 3, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun x ip => x ip + ![0, 1, 2] ip.2
    let g0 : Fin 2 → N.Path → ℝ := fun j ip => ![![2, 1, 0], ![0, 1, 0]] j ip.2
    let B : Fin 2 → ℝ := ![2, 0]
    let S : Set (Fin 2 → ℝ) := {l | (∀ j, 0 ≤ l j) ∧
      ∀ x ∈ N.WE τ (Inst.constExt g0) l, N.Respects (Inst.constExt g0) B x}
    (∀ x ∈ N.feasible, ∀ y ∈ N.feasible, x ≠ y →
      0 < ∑ ip, (τ x ip - τ y ip) * (x ip - y ip)) ∧
    (0 : Fin 2 → ℝ) ∈ S ∧ ![3, 0] ∈ S ∧ ![3 / 2, 0] ∉ S ∧ ¬ Convex ℝ S := by
  intro N τ g0 B S
  have hsum : ∀ f : N.Path → ℝ, ∑ p, f p = f ⟨(), 0⟩ + f ⟨(), 1⟩ + f ⟨(), 2⟩ := by
    intro f
    rw [Fintype.sum_sigma, Fintype.sum_unique, Fin.sum_univ_three]
  have hsumP : ∀ f : Fin 3 → ℝ, ∑ p : N.P (), f p = f 0 + f 1 + f 2 :=
    fun f => Fin.sum_univ_three f
  have hc0 : ∀ (l : Fin 2 → ℝ) (x : N.Flow),
      Inst.pricedCost τ (Inst.constExt g0) l x ⟨(), 0⟩ = x ⟨(), 0⟩ + 2 * l 0 := by
    intro l x
    simp [Inst.pricedCost, Inst.constExt, τ, g0, Fin.sum_univ_two]
    ring
  have hc1 : ∀ (l : Fin 2 → ℝ) (x : N.Flow),
      Inst.pricedCost τ (Inst.constExt g0) l x ⟨(), 1⟩ = x ⟨(), 1⟩ + 1 + l 0 + l 1 := by
    intro l x
    simp [Inst.pricedCost, Inst.constExt, τ, g0, Fin.sum_univ_two]
    ring
  have hc2 : ∀ (l : Fin 2 → ℝ) (x : N.Flow),
      Inst.pricedCost τ (Inst.constExt g0) l x ⟨(), 2⟩ = x ⟨(), 2⟩ + 2 := by
    intro l x
    simp [Inst.pricedCost, Inst.constExt, τ, g0, Fin.sum_univ_two]
  have hG0 : ∀ x : N.Flow,
      Inst.totalExt (Inst.constExt g0) 0 x = 2 * x ⟨(), 0⟩ + x ⟨(), 1⟩ := by
    intro x
    simp only [Inst.totalExt, Inst.constExt, hsum]
    simp [g0]
  have hG1 : ∀ x : N.Flow, Inst.totalExt (Inst.constExt g0) 1 x = x ⟨(), 1⟩ := by
    intro x
    simp only [Inst.totalExt, Inst.constExt, hsum]
    simp [g0]
  -- membership criterion: if every equilibrium leaves the middle path empty
  have hmem : ∀ l : Fin 2 → ℝ, (∀ j, 0 ≤ l j) →
      (∀ x ∈ N.WE τ (Inst.constExt g0) l, x ⟨(), 1⟩ ≤ 0) → l ∈ S := by
    intro l hl hM
    refine ⟨hl, fun x hx j => ?_⟩
    have hd := hx.1.2 ()
    rw [hsumP] at hd
    change x ⟨(), 0⟩ + x ⟨(), 1⟩ + x ⟨(), 2⟩ = 1 at hd
    have h0 := hx.1.1 ⟨(), 0⟩
    have h1 := hx.1.1 ⟨(), 1⟩
    have h2 := hx.1.1 ⟨(), 2⟩
    have hm := hM x hx
    fin_cases j
    · show Inst.totalExt (Inst.constExt g0) 0 x ≤ B 0
      rw [hG0]; simp only [B]; norm_num; linarith
    · show Inst.totalExt (Inst.constExt g0) 1 x ≤ B 1
      rw [hG1]; simp only [B]; norm_num; linarith
  have hS0 : (0 : Fin 2 → ℝ) ∈ S := by
    refine hmem 0 (fun j => le_refl _) fun x hx => ?_
    by_contra hpos
    push Not at hpos
    have hd := hx.1.2 ()
    rw [hsumP] at hd
    change x ⟨(), 0⟩ + x ⟨(), 1⟩ + x ⟨(), 2⟩ = 1 at hd
    have h2 := hx.1.1 ⟨(), 2⟩
    have hw := hx.2 () 1 0 hpos
    rw [hc0, hc1] at hw
    simp at hw
    linarith
  have hS3 : ![3, 0] ∈ S := by
    refine hmem _ (fun j => by fin_cases j <;> norm_num) fun x hx => ?_
    by_contra hpos
    push Not at hpos
    have hd := hx.1.2 ()
    rw [hsumP] at hd
    change x ⟨(), 0⟩ + x ⟨(), 1⟩ + x ⟨(), 2⟩ = 1 at hd
    have h0 := hx.1.1 ⟨(), 0⟩
    have hw := hx.2 () 1 2 hpos
    rw [hc1, hc2] at hw
    simp at hw
    linarith
  have hSm : ![3 / 2, 0] ∉ S := by
    rintro ⟨-, hall⟩
    let x : N.Flow := fun ip => ![0, 1 / 4, 3 / 4] ip.2
    have hx0 : x ⟨(), 0⟩ = 0 := by simp [x]
    have hx1 : x ⟨(), 1⟩ = 1 / 4 := by simp [x]
    have hx2 : x ⟨(), 2⟩ = 3 / 4 := by simp [x]
    have hxWE : x ∈ N.WE τ (Inst.constExt g0) ![3 / 2, 0] := by
      refine ⟨⟨fun ip => ?_, fun i => ?_⟩, fun i p q hp => ?_⟩
      · rcases ip with ⟨⟨⟩, r⟩
        fin_cases r <;> simp [x] <;> norm_num
      · cases i
        show ∑ p : N.P (), x ⟨(), p⟩ = 1
        rw [hsumP]
        show x ⟨(), 0⟩ + x ⟨(), 1⟩ + x ⟨(), 2⟩ = 1
        rw [hx0, hx1, hx2]; norm_num
      · cases i
        have e0 := hc0 ![3 / 2, 0] x
        have e1 := hc1 ![3 / 2, 0] x
        have e2 := hc2 ![3 / 2, 0] x
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hx0, hx1, hx2] at e0 e1 e2
        fin_cases p
        · exfalso
          change 0 < x ⟨(), 0⟩ at hp
          rw [hx0] at hp; exact lt_irrefl _ hp
        · fin_cases q
          · show _ ≤ Inst.pricedCost τ (Inst.constExt g0) ![3 / 2, 0] x ⟨(), 0⟩
            change Inst.pricedCost τ (Inst.constExt g0) ![3 / 2, 0] x ⟨(), 1⟩ ≤ _
            rw [e0, e1]; norm_num
          · exact le_refl _
          · change Inst.pricedCost τ (Inst.constExt g0) ![3 / 2, 0] x ⟨(), 1⟩ ≤
              Inst.pricedCost τ (Inst.constExt g0) ![3 / 2, 0] x ⟨(), 2⟩
            rw [e1, e2]; norm_num
        · fin_cases q
          · change Inst.pricedCost τ (Inst.constExt g0) ![3 / 2, 0] x ⟨(), 2⟩ ≤
              Inst.pricedCost τ (Inst.constExt g0) ![3 / 2, 0] x ⟨(), 0⟩
            rw [e0, e2]; norm_num
          · change Inst.pricedCost τ (Inst.constExt g0) ![3 / 2, 0] x ⟨(), 2⟩ ≤
              Inst.pricedCost τ (Inst.constExt g0) ![3 / 2, 0] x ⟨(), 1⟩
            rw [e1, e2]; norm_num
          · exact le_refl _
    have := hall x hxWE 1
    rw [hG1, hx1] at this
    simp [B] at this
    linarith
  refine ⟨fun x _ y _ hxy => ?_, hS0, hS3, hSm, fun hconv => hSm ?_⟩
  · obtain ⟨ip, hip⟩ := Function.ne_iff.mp hxy
    have e : ∀ i, (τ x i - τ y i) * (x i - y i) = (x i - y i) * (x i - y i) := by
      intro i; simp only [τ]; ring
    simp only [e]
    apply Finset.sum_pos' (fun i _ => mul_self_nonneg (x i - y i))
    exact ⟨ip, Finset.mem_univ _, mul_self_pos.mpr (sub_ne_zero.mpr hip)⟩
  · have h := hconv hS0 hS3 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    convert h using 1
    funext j
    fin_cases j <;> simp <;> norm_num
