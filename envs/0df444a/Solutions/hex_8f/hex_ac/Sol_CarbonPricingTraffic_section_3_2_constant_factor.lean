-- Prove2me | solution 1 for CarbonPricingTraffic.section_3_2_constant_factor
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:08:32.437767+00:00
-- url     : https://prove2.me/submissions/01b4be9f-37f8-488b-8cf0-48f60fdc9e92

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness
import Theorems.hex_92.hex_6f.Thm_CarbonPricingTraffic_corollary_3_2
import Theorems.hex_8f.hex_0e.Thm_CarbonPricingTraffic_proposition_3_1

open CarbonPricingTraffic in
theorem solution :
    let C : FunctionClass := fun N c => ∃ g0 : N.Flow, (∀ ip, 0 ≤ g0 ip) ∧ c = fun _ => g0
    priceOfStability C = 1 ∧ implementabilityFactor C = 1 ∧ smoothnessBound C = 1 := by
  intro C
  have hC : IsContinuousClass C := by
    rintro N c ⟨g0, hg0, rfl⟩
    exact ⟨continuousOn_const, fun _ _ ip => hg0 ip⟩
  have hR : smoothnessBound C ≤ 1 := by
    unfold smoothnessBound
    refine iSup_le fun N => iSup_le fun c => iSup_le fun hc => ?_
    obtain ⟨g0, hg0, rfl⟩ := hc
    have hsm : IsSmooth N (fun _ => g0) 1 0 :=
      ⟨one_pos, le_refl _, one_pos, fun _ _ ip => hg0 ip, fun x _ y _ => by simp⟩
    refine iInf_le_of_le 1 (iInf_le_of_le 0 (iInf_le_of_le hsm (le_of_eq ?_)))
    norm_num
  have hσ := corollary_3_2 C hC
  have hP := proposition_3_1 C hC
  have hPoS : 1 ≤ priceOfStability C := by
    let N : Inst := { I := Unit, P := fun _ => Unit, d := fun _ => 1, d_pos := fun _ => one_pos }
    let c : N.Flow → N.Flow := fun _ _ => 1
    have hmem : C N c := ⟨fun _ => 1, fun _ => zero_le_one, rfl⟩
    have hsum : ∀ f : N.Path → ℝ, ∑ ip, f ip = f ⟨(), ()⟩ := by
      intro f
      rw [Fintype.sum_sigma, Fintype.sum_unique, Fintype.sum_unique]
    have hfe : ∀ x ∈ N.feasible, x ⟨(), ()⟩ = 1 := by
      intro x hx; have := hx.2 (); rw [Fintype.sum_unique] at this; exact this
    have htt : ∀ x : N.Flow, totalTravel c x = x ⟨(), ()⟩ := by
      intro x; unfold totalTravel; rw [hsum]; simp [c]
    let x1 : N.Flow := fun _ => 1
    have hx1 : x1 ∈ N.feasible := by
      refine ⟨fun _ => zero_le_one, fun i => ?_⟩
      rw [Fintype.sum_unique]
    have hnum : ENNReal.ofReal 1 ≤ ⨅ (x : N.Flow) (_ : N.IsWardrop c x),
        ENNReal.ofReal (totalTravel c x) :=
      le_iInf₂ fun x hx => by rw [htt, hfe x hx.1]
    have hden : (⨅ (x : N.Flow) (_ : x ∈ N.feasible), ENNReal.ofReal (totalTravel c x)) ≤
        ENNReal.ofReal 1 := (iInf₂_le x1 hx1).trans (by rw [htt])
    unfold priceOfStability
    refine le_iSup_of_le N (le_iSup_of_le c (le_iSup_of_le hmem ?_))
    calc (1 : ENNReal) = ENNReal.ofReal 1 / ENNReal.ofReal 1 := by
          rw [ENNReal.ofReal_one, ENNReal.div_self one_ne_zero ENNReal.one_ne_top]
      _ ≤ _ := ENNReal.div_le_div hnum hden
  refine ⟨le_antisymm (hP.trans (hσ.trans hR)) hPoS,
    le_antisymm (hσ.trans hR) (hPoS.trans hP), le_antisymm hR (hPoS.trans (hP.trans hσ))⟩
