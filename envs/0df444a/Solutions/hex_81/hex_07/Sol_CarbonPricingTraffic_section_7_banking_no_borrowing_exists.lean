-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_banking_no_borrowing_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:51:47.297266+00:00
-- url     : https://prove2.me/submissions/99217551-f7fa-4593-a690-a3b47c5f909f

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_90.hex_cd.Thm_CarbonPricingTraffic_section_5_3_market_equilibrium_multi

open CarbonPricingTraffic in
theorem solution {n : ℕ} (N : Fin n → Inst)
    (τ : ∀ s, (N s).Flow → (N s).Flow) (hτ : ∀ s, ContinuousOn (τ s) (N s).feasible)
    (g0 : ∀ s, (N s).Path → ℝ) (A : Fin n → ℝ)
    (hA : ∃ y : ∀ s, (N s).Flow, (∀ s, y s ∈ (N s).feasible) ∧
      ∀ r, ∑ s ∈ Finset.univ.filter (fun s => s ≤ r), (N s).G1 (g0 s) (y s) < A r) :
    ∃ μ : Fin n → ℝ, (∀ r, 0 ≤ μ r) ∧ ∃ x : ∀ s, (N s).Flow,
      (∀ s, x s ∈ (N s).WE1 (τ s) (g0 s) (∑ r ∈ Finset.univ.filter (fun r => s ≤ r), μ r)) ∧
      (∀ r, ∑ s ∈ Finset.univ.filter (fun s => s ≤ r), (N s).G1 (g0 s) (x s) ≤ A r) ∧
      ∀ r, μ r * (∑ s ∈ Finset.univ.filter (fun s => s ≤ r), (N s).G1 (g0 s) (x s) - A r) = 0 := by
  classical
  let N' : Inst :=
    { I := Σ s, (N s).I, P := fun si => (N si.1).P si.2, d := fun si => (N si.1).d si.2,
      d_pos := fun si => (N si.1).d_pos si.2 }
  let R : N'.Flow → ∀ s, (N s).Flow := fun x' s ip => x' ⟨⟨s, ip.1⟩, ip.2⟩
  let E : (∀ s, (N s).Flow) → N'.Flow := fun x ip' => x ip'.1.1 ⟨ip'.1.2, ip'.2⟩
  have hRE : ∀ x s, R (E x) s = x s := fun x s => rfl
  let τ' : N'.Flow → N'.Flow := fun x' ip' => τ ip'.1.1 (R x' ip'.1.1) ⟨ip'.1.2, ip'.2⟩
  let g' : Fin n → N'.Path → ℝ := fun r ip' =>
    if ip'.1.1 ≤ r then g0 ip'.1.1 ⟨ip'.1.2, ip'.2⟩ else 0
  have hT : ∀ x' r, Inst.totalExt (Inst.constExt g') r x' =
      ∑ s ∈ Finset.univ.filter (fun s => s ≤ r), (N s).G1 (g0 s) (R x' s) := by
    intro x' r
    simp only [Inst.totalExt, Inst.constExt]
    rw [Fintype.sum_sigma, Fintype.sum_sigma, Finset.sum_filter]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [Inst.G1]
    rw [Fintype.sum_sigma]
    split_ifs with h
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun p _ => ?_
      simp only [g', if_pos h]
      rfl
    · refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun p _ => ?_
      simp only [g', if_neg h, zero_mul]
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
  obtain ⟨y, hy, hyA⟩ := hA
  have hB' : ∃ y' ∈ N'.feasible, N'.StrictlyRespects (Inst.constExt g') A y' := by
    refine ⟨E y, (hfeas _).2 fun s => (hRE y s).symm ▸ hy s, fun r => ?_⟩
    rw [hT]; exact hyA r
  obtain ⟨μ, hμ, x', hx', hresp, hcs⟩ :=
    section_5_3_market_equilibrium_multi N' τ' hτ' g' A hB'
  have hprice : ∀ (s : Fin n) (i : (N s).I) (p : (N s).P i),
      Inst.pricedCost τ' (Inst.constExt g') μ x' ⟨⟨s, i⟩, p⟩ =
        τ s (R x' s) ⟨i, p⟩ +
          (∑ r ∈ Finset.univ.filter (fun r => s ≤ r), μ r) * g0 s ⟨i, p⟩ := by
    intro s i p
    simp only [Inst.pricedCost, Inst.constExt, g', Finset.sum_filter, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> simp
  refine ⟨μ, hμ, R x', fun s => ⟨(hfeas x').1 hx'.1 s, fun i p q hp => ?_⟩, fun r => ?_,
    fun r => ?_⟩
  · have h := hx'.2 ⟨s, i⟩ p q hp
    rw [hprice, hprice] at h
    simpa [Inst.pricedCost, Inst.single] using h
  · rw [← hT]; exact hresp r
  · rw [← hT]; exact hcs r
