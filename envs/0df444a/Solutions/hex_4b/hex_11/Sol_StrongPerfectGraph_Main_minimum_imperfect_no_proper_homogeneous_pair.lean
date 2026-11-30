-- Prove2me | solution 1 for StrongPerfectGraph.Main.minimum_imperfect_no_proper_homogeneous_pair
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:59:16.856065+00:00
-- url     : https://prove2.me/submissions/869137e2-f988-4282-a115-b7c7c1274d2a

import Mathlib
import Definitions.hex_87.hex_da.Def_StrongPerfectGraph_Main_IsMinimumImperfect
import Definitions.hex_1f.hex_d6.Def_StrongPerfectGraph_Main_IsProperHomogeneousPair
import Theorems.hex_12.hex_95.Thm_SPGT_minimum_imperfect_no_mjoin

open SPGT StrongPerfectGraph.Main

theorem solution {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsMinimumImperfect G) : ¬ IsProperHomogeneousPair G := by
  rintro ⟨A, B, hA, hB, hAB, h1, h2, ⟨v1, hv1⟩, ⟨v2, hv2⟩, ⟨v3, hv3⟩, ⟨v4, hv4⟩⟩
  have e1 : ∀ v, (IsCompleteTo G v A ∨ IsAnticompleteTo G v A) ↔ (v ∉ A ∧ v ∉ B) := by
    intro v
    have := Set.ext_iff.mp h1 v
    simpa only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_compl_iff, not_or] using this
  have e2 : ∀ v, (IsCompleteTo G v B ∨ IsAnticompleteTo G v B) ↔ (v ∉ A ∧ v ∉ B) := by
    intro v
    have := Set.ext_iff.mp h2 v
    simpa only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_compl_iff, not_or] using this
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hv1 hv2 hv3 hv4
  apply minimum_imperfect_no_mjoin G hG
  refine ⟨A, B, hA, hB, hAB, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a ha
    have hn : ¬ (IsCompleteTo G a B ∨ IsAnticompleteTo G a B) := fun h => ((e2 a).mp h).1 ha
    simp only [IsCompleteTo, IsAnticompleteTo, not_or, not_forall, not_not] at hn
    obtain ⟨⟨b, hb, hb1⟩, ⟨b', hb', hb'1⟩⟩ := hn
    exact ⟨⟨b', hb', hb'1⟩, ⟨b, hb, hb1⟩⟩
  · intro b hb
    have hn : ¬ (IsCompleteTo G b A ∨ IsAnticompleteTo G b A) := fun h => ((e1 b).mp h).2 hb
    simp only [IsCompleteTo, IsAnticompleteTo, not_or, not_forall, not_not] at hn
    obtain ⟨⟨a, ha, ha1⟩, ⟨a', ha', ha'1⟩⟩ := hn
    exact ⟨⟨a', ha', ha'1⟩, ⟨a, ha, ha1⟩⟩
  · intro v h1v h2v
    exact ⟨(e1 v).mpr ⟨h1v, h2v⟩, (e2 v).mpr ⟨h1v, h2v⟩⟩
  · exact ⟨v1, ((e1 v1).mp (Or.inl hv1.1)).1, ((e1 v1).mp (Or.inl hv1.1)).2, hv1.1, hv1.2⟩
  · exact ⟨v2, ((e1 v2).mp (Or.inl hv2.1)).1, ((e1 v2).mp (Or.inl hv2.1)).2, hv2.1, hv2.2⟩
  · exact ⟨v3, ((e1 v3).mp (Or.inr hv3.1)).1, ((e1 v3).mp (Or.inr hv3.1)).2, hv3.1, hv3.2⟩
  · exact ⟨v4, ((e1 v4).mp (Or.inr hv4.1)).1, ((e1 v4).mp (Or.inr hv4.1)).2, hv4.1, hv4.2⟩
