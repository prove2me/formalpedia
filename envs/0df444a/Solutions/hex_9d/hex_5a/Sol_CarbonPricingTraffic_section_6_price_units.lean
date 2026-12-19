-- Prove2me | solution 1 for CarbonPricingTraffic.section_6_price_units
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:03:12.266483+00:00
-- url     : https://prove2.me/submissions/82c81739-8857-49c8-9abf-33bfc96f0efc

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow) (g0 : N.Path → ℝ) (lam : ℝ) :
    (∀ v : ℝ, 0 < v → N.WE1 (fun x ip => v * τ x ip) g0 (v * lam) = N.WE1 τ g0 lam) ∧
    ∀ s : ℝ, 0 < s →
      N.WE1 τ (fun ip => s * g0 ip) lam = N.WE1 τ g0 (s * lam) ∧
      ∀ x : N.Flow, N.G1 (fun ip => s * g0 ip) x = s * N.G1 g0 x := by
  have hc : ∀ (τ' : N.Flow → N.Flow) (g' : N.Path → ℝ) (t : ℝ) (x : N.Flow) (ip : N.Path),
      Inst.pricedCost τ' (N.single g') (fun _ => t) x ip = τ' x ip + t * g' ip := by
    intro τ' g' t x ip
    simp [Inst.pricedCost, Inst.single]
  refine ⟨fun v hv => ?_, fun s hs => ⟨?_, fun x => ?_⟩⟩
  · ext x
    simp only [Inst.WE1, Inst.WE, Set.mem_setOf_eq, Inst.IsWardrop, hc]
    refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun p =>
      forall_congr' fun q => imp_congr_right fun _ => ?_
    constructor
    · intro h
      have : v * (τ x ⟨i, p⟩ + lam * g0 ⟨i, p⟩) ≤ v * (τ x ⟨i, q⟩ + lam * g0 ⟨i, q⟩) := by
        linarith
      exact le_of_mul_le_mul_left this hv
    · intro h
      nlinarith
  · ext x
    simp only [Inst.WE1, Inst.WE, Set.mem_setOf_eq, Inst.IsWardrop, hc]
    refine and_congr_right fun _ => forall_congr' fun i => forall_congr' fun p =>
      forall_congr' fun q => imp_congr_right fun _ => ?_
    constructor <;> intro h <;> linarith
  · simp only [Inst.G1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ip _ => ?_
    ring
