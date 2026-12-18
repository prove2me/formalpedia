-- Prove2me | solution 1 for CarbonPricingTraffic.lemma_5_6_endpoints_well_defined
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T00:56:25.204296+00:00
-- url     : https://prove2.me/submissions/337315c1-0485-4f3d-8dce-fae340d1e5f0

import Mathlib

theorem solution (Lle Lge : Set ℝ) (hle0 : ∀ l ∈ Lle, 0 ≤ l)
    (hge0 : ∀ l ∈ Lge, 0 ≤ l) :
    (Lle.Nonempty → IsClosed Lle → ∃ m, IsLeast Lle m ∧ 0 ≤ m) ∧
    (IsClosed Lge → BddAbove Lge →
      IsGreatest (Lge ∪ {0}) (sSup (Lge ∪ {0})) ∧ 0 ≤ sSup (Lge ∪ {0})) := by
  refine ⟨fun hne hcl => ?_, fun hcl hbdd => ?_⟩
  · have hbdd : BddBelow Lle := ⟨0, fun l hl => hle0 l hl⟩
    have hmem := hcl.csInf_mem hne hbdd
    exact ⟨sInf Lle, ⟨hmem, fun l hl => csInf_le hbdd hl⟩, hle0 _ hmem⟩
  · have hbdd' : BddAbove (Lge ∪ {0}) := hbdd.union bddAbove_singleton
    have hmem : sSup (Lge ∪ {0}) ∈ Lge ∪ {0} :=
      (hcl.union isClosed_singleton).csSup_mem ⟨0, Or.inr rfl⟩ hbdd'
    refine ⟨⟨hmem, fun l hl => le_csSup hbdd' hl⟩, ?_⟩
    exact le_csSup hbdd' (Or.inr rfl)
