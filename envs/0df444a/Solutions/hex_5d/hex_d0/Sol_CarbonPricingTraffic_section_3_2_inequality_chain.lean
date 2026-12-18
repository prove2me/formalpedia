-- Prove2me | solution 1 for CarbonPricingTraffic.section_3_2_inequality_chain
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T02:35:55.421943+00:00
-- url     : https://prove2.me/submissions/e825e144-7f2e-4f5a-8765-0dfc018d8c62

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness
import Theorems.hex_8f.hex_0e.Thm_CarbonPricingTraffic_proposition_3_1
import Theorems.hex_92.hex_6f.Thm_CarbonPricingTraffic_corollary_3_2
import Theorems.hex_a4.hex_71.Thm_CarbonPricingTraffic_definition_3_1_poa_le_smoothness_bound

open CarbonPricingTraffic in
theorem solution (C : FunctionClass) (hC : IsContinuousClass C) :
    priceOfStability C ≤ implementabilityFactor C ∧
    implementabilityFactor C ≤ smoothnessBound C ∧
    priceOfStability C ≤ smoothnessBound C ∧
    (⨆ (N : Inst) (τ : N.Flow → N.Flow) (_ : C N τ) (x : N.Flow) (_ : N.IsWardrop τ x)
        (y : N.Flow) (_ : y ∈ N.feasible) (_ : 0 < totalTravel τ y),
        ENNReal.ofReal (totalTravel τ x) / ENNReal.ofReal (totalTravel τ y)) ≤ smoothnessBound C := by
  have h1 := proposition_3_1 C hC
  have h2 := corollary_3_2 C hC
  refine ⟨h1, h2, h1.trans h2, ?_⟩
  refine iSup_le fun N => iSup_le fun τ => iSup_le fun hc => iSup_le fun x => iSup_le fun hx =>
    iSup_le fun y => iSup_le fun hy => iSup_le fun hpos => ?_
  have hc0 : ENNReal.ofReal (totalTravel τ y) ≠ 0 := by simp [hpos]
  rw [ENNReal.div_le_iff_le_mul (Or.inl hc0) (Or.inl ENNReal.ofReal_ne_top)]
  exact definition_3_1_poa_le_smoothness_bound C N τ hc x hx y hy hpos
