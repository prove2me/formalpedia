-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_intertemporal_banking_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:43:17.78572+00:00
-- url     : https://prove2.me/submissions/de7a2a28-2d12-4f33-b4d1-575e1ed464c7

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_66.hex_b7.Thm_CarbonPricingTraffic_section_5_3_market_equilibrium_exists_continuous

open CarbonPricingTraffic in
theorem solution {S : Type} [Fintype S] (N : S → Inst)
    (τ : ∀ s, (N s).Flow → (N s).Flow) (hτ : ∀ s, ContinuousOn (τ s) (N s).feasible)
    (g0 : ∀ s, (N s).Path → ℝ) (hg0 : ∀ s ip, 0 ≤ g0 s ip) (B : ℝ)
    (hB : ∃ y : ∀ s, (N s).Flow, (∀ s, y s ∈ (N s).feasible) ∧ ∑ s, (N s).G1 (g0 s) (y s) ≤ B) :
    ∃ t : ℝ, 0 ≤ t ∧ ∃ x : ∀ s, (N s).Flow, (∀ s, x s ∈ (N s).WE1 (τ s) (g0 s) t) ∧
      ∑ s, (N s).G1 (g0 s) (x s) ≤ B ∧ t * (∑ s, (N s).G1 (g0 s) (x s) - B) = 0 := by
  let N' : Inst :=
    { I := Σ s, (N s).I, P := fun si => (N si.1).P si.2, d := fun si => (N si.1).d si.2,
      d_pos := fun si => (N si.1).d_pos si.2 }
  let R : N'.Flow → ∀ s, (N s).Flow := fun x' s ip => x' ⟨⟨s, ip.1⟩, ip.2⟩
  let E : (∀ s, (N s).Flow) → N'.Flow := fun x ip' => x ip'.1.1 ⟨ip'.1.2, ip'.2⟩
  have hRE : ∀ x s, R (E x) s = x s := fun x s => rfl
  let τ' : N'.Flow → N'.Flow := fun x' ip' => τ ip'.1.1 (R x' ip'.1.1) ⟨ip'.1.2, ip'.2⟩
  let g' : N'.Path → ℝ := fun ip' => g0 ip'.1.1 ⟨ip'.1.2, ip'.2⟩
  have hG : ∀ x', N'.G1 g' x' = ∑ s, (N s).G1 (g0 s) (R x' s) := by
    intro x'
    simp only [Inst.G1]
    rw [Fintype.sum_sigma, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Fintype.sum_sigma]
  have hfeas : ∀ x', x' ∈ N'.feasible ↔ ∀ s, R x' s ∈ (N s).feasible := by
    intro x'
    constructor
    · rintro ⟨h0, hd⟩ s
      exact ⟨fun ip => h0 _, fun i => hd ⟨s, i⟩⟩
    · intro h
      refine ⟨fun ip' => ?_, fun si => ?_⟩
      · obtain ⟨⟨s, i⟩, p⟩ := ip'
        exact (h s).1 ⟨i, p⟩
      · obtain ⟨s, i⟩ := si
        exact (h s).2 i
  have hRc : ∀ s, Continuous fun x' : N'.Flow => R x' s := fun s =>
    continuous_pi fun ip => continuous_apply _
  have hτ' : ContinuousOn τ' N'.feasible := by
    refine continuousOn_pi.2 fun ip' => ?_
    obtain ⟨⟨s, i⟩, p⟩ := ip'
    have h1 : ContinuousOn (fun x' : N'.Flow => τ s (R x' s)) N'.feasible :=
      (hτ s).comp (hRc s).continuousOn fun x' hx' => (hfeas x').1 hx' s
    exact (continuous_apply (⟨i, p⟩ : (N s).Path)).comp_continuousOn h1
  have hg' : ∀ ip', 0 ≤ g' ip' := fun ip' => hg0 _ _
  obtain ⟨y, hy, hyB⟩ := hB
  have hB' : ∃ y' ∈ N'.feasible, N'.G1 g' y' ≤ B :=
    ⟨E y, (hfeas _).2 fun s => (hRE y s).symm ▸ hy s, by rw [hG]; exact hyB⟩
  obtain ⟨t, ht, x', hx', hle, hcs⟩ :=
    section_5_3_market_equilibrium_exists_continuous N' τ' hτ' g' hg' B hB'
  refine ⟨t, ht, R x', fun s => ⟨(hfeas x').1 hx'.1 s, fun i p q hp => ?_⟩, ?_, ?_⟩
  · exact hx'.2 ⟨s, i⟩ p q hp
  · rw [← hG]; exact hle
  · rw [← hG]; exact hcs
