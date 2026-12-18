-- Prove2me | solution 1 for CarbonPricingTraffic.section_1_implementable_flows_curve
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:39:14.295225+00:00
-- url     : https://prove2.me/submissions/3c119276-720c-46f4-bde9-da13c18bd680

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_39.hex_26.Thm_CarbonPricingTraffic_lemma_4_1_monotone_costs
import Theorems.hex_a9.hex_00.Thm_CarbonPricingTraffic_section_1_equilibrium_curve_strictly_monotone

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow)
    (hτ : ContinuousOn τ N.feasible)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, x ≠ y →
      0 < ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g0 : N.Path → ℝ) (hg0 : ∀ ip, 0 ≤ g0 ip) :
    ∃ (xc : ℝ → N.Flow) (T : ℝ), Continuous xc ∧ 0 ≤ T ∧ (∀ t, N.WE1 τ g0 t = {xc t}) ∧
      (∀ t, T ≤ t → xc t = xc T) ∧
      {x | N.FlowImplementable τ (N.single g0) x} = xc '' Set.Icc 0 T ∧
      IsCompact {x | N.FlowImplementable τ (N.single g0) x} ∧
      IsConnected {x | N.FlowImplementable τ (N.single g0) x} := by
  obtain ⟨xc, hcont, hW, -, T, hT0, hmin, -⟩ :=
    section_1_equilibrium_curve_strictly_monotone N τ hτ hsm g0 hg0
  have hmem : ∀ t, xc t ∈ N.WE1 τ g0 t := fun t => by rw [hW]; rfl
  have hmon : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible, 0 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip) := by
    intro x hx y hy
    by_cases hxy : x = y
    · subst hxy; simp
    · exact (hsm x hx y hy hxy).le
  have hconst : ∀ t, T ≤ t → xc t = xc T := by
    intro t ht
    by_contra hne
    have L := (lemma_4_1_monotone_costs N τ hmon (fun (_ : Unit) => g0) (fun _ => T) (fun _ => t)
      (xc T) (xc t) (hmem T) (hmem t)).1
    have e : ∑ j : Unit, ((fun _ => t) j - (fun _ => T) j) *
        (Inst.totalExt (Inst.constExt fun _ => g0) j (xc t) -
          Inst.totalExt (Inst.constExt fun _ => g0) j (xc T)) =
        (t - T) * (N.G1 g0 (xc t) - N.G1 g0 (xc T)) := by
      rw [Fintype.sum_unique (fun j : Unit => ((fun _ => t) j - (fun _ => T) j) *
        (Inst.totalExt (Inst.constExt fun _ => g0) j (xc t) -
          Inst.totalExt (Inst.constExt fun _ => g0) j (xc T)))]
      rfl
    rw [e] at L
    have hG : N.G1 g0 (xc t) = N.G1 g0 (xc T) :=
      le_antisymm (hmin t ht _ (hmem T).1) (hmin T le_rfl _ (hmem t).1)
    rw [hG, sub_self, mul_zero, zero_add] at L
    have := hsm (xc t) (hmem t).1 (xc T) (hmem T).1 hne
    linarith
  have hset : {x | N.FlowImplementable τ (N.single g0) x} = xc '' Set.Icc 0 T := by
    ext x
    constructor
    · rintro ⟨price, hp, hx⟩
      have hpr : price = fun _ => price () := funext fun u => rfl
      have hx' : x ∈ N.WE1 τ g0 (price ()) := by rw [hpr] at hx; exact hx
      rw [hW] at hx'
      have hx'' : x = xc (price ()) := hx'
      rcases le_or_gt (price ()) T with hle | hgt
      · exact ⟨price (), ⟨hp (), hle⟩, hx''.symm⟩
      · exact ⟨T, ⟨hT0, le_rfl⟩, by rw [hx'', hconst _ hgt.le]⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨fun _ => t, fun _ => ht.1, hmem t⟩
  have hcpt : IsCompact (xc '' Set.Icc 0 T) := isCompact_Icc.image hcont
  have hconn : IsConnected (xc '' Set.Icc 0 T) := (isConnected_Icc hT0).image _ hcont.continuousOn
  refine ⟨xc, T, hcont, hT0, hW, hconst, hset, ?_, ?_⟩
  · rw [hset]; exact hcpt
  · rw [hset]; exact hconn
