-- Prove2me | solution 1 for CarbonPricingTraffic.definition_3_1_smoothness_bound_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T02:26:21.633894+00:00
-- url     : https://prove2.me/submissions/6f888853-3a27-405d-a5c2-f436d242b4f2

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_c5.hex_db.Def_CarbonPricingTraffic_Smoothness

open CarbonPricingTraffic in
theorem solution (C : FunctionClass) (β : ℝ) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1)
    (hnn : ∀ (N : Inst) (c : N.Flow → N.Flow), C N c → ∀ x ∈ N.feasible, ∀ ip, 0 ≤ c x ip)
    (hβ : ∀ (N : Inst) (c : N.Flow → N.Flow), C N c → ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      ∑ ip, (c x ip - c y ip) * y ip ≤ β * ∑ ip, c x ip * x ip) :
    (∀ (N : Inst) (c : N.Flow → N.Flow), C N c → IsSmooth N c 1 β) ∧
      smoothnessBound C ≤ ENNReal.ofReal (1 / (1 - β)) := by
  have hs : ∀ (N : Inst) (c : N.Flow → N.Flow), C N c → IsSmooth N c 1 β := by
    intro N c hc
    refine ⟨one_pos, hβ0, hβ1, hnn N c hc, fun x hx y hy => ?_⟩
    have h := hβ N c hc x hx y hy
    have e : ∑ ip, (c x ip - c y ip) * y ip = ∑ ip, c x ip * y ip - ∑ ip, c y ip * y ip := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ip _ => by ring
    rw [e] at h
    linarith
  refine ⟨hs, ?_⟩
  unfold smoothnessBound
  refine iSup_le fun N => iSup_le fun c => iSup_le fun hc => ?_
  exact (iInf_le_of_le 1 (iInf_le_of_le β (iInf_le_of_le (hs N c hc) le_rfl)))
