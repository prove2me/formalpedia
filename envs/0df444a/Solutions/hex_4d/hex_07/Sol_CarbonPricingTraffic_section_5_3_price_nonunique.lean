-- Prove2me | solution 1 for CarbonPricingTraffic.section_5_3_price_nonunique
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T02:21:15.594469+00:00
-- url     : https://prove2.me/submissions/27ee89d2-e6a2-4797-9a6d-dad2507f9b6e

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_72.hex_da.Def_CarbonPricingTraffic_CreditScheme

open CarbonPricingTraffic in
theorem solution :
    let N : Inst := { I := Unit, P := fun _ => Fin 2, d := fun _ => 1, d_pos := fun _ => one_pos }
    let τ : N.Flow → N.Flow := fun _ ip => if ip.2 = 0 then 0 else 1
    let g0 : N.Path → ℝ := fun ip => if ip.2 = 0 then 1 else 0
    (∀ ip, 0 ≤ g0 ip) ∧ (∃ x ∈ N.feasible, N.G1 g0 x ≤ 1) ∧
      ∀ t : ℝ, N.IsMarketEqPrice τ g0 1 t ↔ t ∈ Set.Icc (0 : ℝ) 1 := by
  intro N τ g0
  have hsum : ∀ f : N.Path → ℝ, ∑ ip, f ip = f ⟨(), 0⟩ + f ⟨(), 1⟩ := by
    intro f
    rw [Fintype.sum_sigma]
    simp [Fin.sum_univ_two, N]
  have hG : ∀ x : N.Flow, N.G1 g0 x = x ⟨(), 0⟩ := by
    intro x
    simp only [Inst.G1]
    rw [hsum]
    simp [g0]
  -- the flow sending everything on path 0
  let x0 : N.Flow := fun ip => if ip.2 = 0 then 1 else 0
  have hx0 : x0 ∈ N.feasible := by
    refine ⟨fun ip => by simp only [x0]; split_ifs <;> norm_num, fun i => ?_⟩
    have : ∑ p : N.P i, x0 ⟨i, p⟩ = x0 ⟨i, 0⟩ + x0 ⟨i, 1⟩ := by
      simp [Fin.sum_univ_two, N]
    rw [this]; simp [x0, N]
  have hcost : ∀ (t : ℝ) (x : N.Flow) (ip : N.Path),
      Inst.pricedCost τ (N.single g0) (fun _ => t) x ip =
        (if ip.2 = 0 then 0 else 1) + t * (if ip.2 = 0 then 1 else 0) := by
    intro t x ip
    simp [Inst.pricedCost, Inst.single, τ, g0]
  refine ⟨fun ip => by simp only [g0]; split_ifs <;> norm_num, ⟨x0, hx0, ?_⟩, fun t => ?_⟩
  · rw [hG]; simp [x0]
  constructor
  · rintro ⟨x, ht0, hWE, hle, hcs⟩
    refine ⟨ht0, ?_⟩
    by_contra h1
    push_neg at h1
    have hx0' : x ⟨(), 0⟩ = 0 := by
      rcases (hWE.1.1 ⟨(), 0⟩).lt_or_eq with hpos | hz
      · have := hWE.2 () 0 1 hpos
        rw [hcost, hcost] at this
        simp at this
        linarith
      · exact hz.symm
    rw [hG, hx0'] at hcs
    have : t = 0 := by linarith
    linarith
  · rintro ⟨ht0, ht1⟩
    refine ⟨x0, ht0, ⟨hx0, fun i p q hp => ?_⟩, ?_, ?_⟩
    · have hp0 : p = 0 := by
        by_contra hne
        simp [x0, hne] at hp
      subst hp0
      change Inst.pricedCost τ (N.single g0) (fun _ => t) x0 ⟨i, 0⟩ ≤
        Inst.pricedCost τ (N.single g0) (fun _ => t) x0 ⟨i, q⟩
      rw [hcost, hcost]
      fin_cases q <;> simp <;> linarith
    · rw [hG]; simp [x0]
    · rw [hG]; simp [x0]
