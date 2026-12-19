-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_speed_dependent_vehicle_classes
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:47:41.136233+00:00
-- url     : https://prove2.me/submissions/078c1c14-0432-4b67-9859-f056cd125591

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow)
    (ℓ : N.Path → ℝ) (a c : N.I → ℝ) (ha : ∀ i, 0 ≤ a i) (hc : ∀ i, 0 ≤ c i) (lam : ℝ)
    (hlam : 0 ≤ lam) :
    let g : Unit → N.Flow → N.Flow := fun _ x ip => a ip.1 * ℓ ip + c ip.1 * τ x ip
    let μ : N.I → ℝ := fun i => lam * a i / (1 + lam * c i)
    N.WE τ g (fun _ => lam) = {x | N.IsWardrop (fun y ip => τ y ip + μ ip.1 * ℓ ip) x} ∧
    (∀ i, 0 ≤ μ i) ∧ (∀ i, 0 < c i → μ i ≤ a i / c i) := by
  intro g μ
  refine ⟨?_, fun i => div_nonneg (mul_nonneg hlam (ha i)) (by nlinarith [hc i]),
    fun i hci => ?_⟩
  · ext x
    simp only [Inst.WE, Inst.IsWardrop, Set.mem_setOf_eq, Inst.pricedCost, g,
      Finset.univ_unique, Finset.sum_singleton]
    refine and_congr Iff.rfl (forall_congr' fun i => forall_congr' fun p => forall_congr' fun q =>
      imp_congr_right fun _ => ?_)
    have hk : 0 < 1 + lam * c i := by nlinarith [hc i]
    have key : ∀ r : N.P i, τ x ⟨i, r⟩ + lam * (a i * ℓ ⟨i, r⟩ + c i * τ x ⟨i, r⟩) =
        (1 + lam * c i) * (τ x ⟨i, r⟩ + μ i * ℓ ⟨i, r⟩) := by
      intro r; simp only [μ]; field_simp; ring
    rw [key, key]
    exact ⟨fun h => le_of_mul_le_mul_left h hk, fun h => mul_le_mul_of_nonneg_left h hk.le⟩
  · have h1 : 0 < 1 + lam * c i := by nlinarith [hc i]
    simp only [μ]
    rw [div_le_div_iff₀ h1 hci]
    nlinarith [mul_nonneg (ha i) (hc i), mul_nonneg (mul_nonneg (ha i) (hc i)) hlam, ha i]
