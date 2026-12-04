-- Prove2me | solution 1 for KarlinDynamicProgramming.Uniqueness.bellman_two_step_expansion
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T09:45:36.716792+00:00
-- url     : https://prove2.me/submissions/36738d8e-dca5-471b-b4b4-7dd45edc1a66

import Definitions.hex_2b.hex_49.Def_KarlinDynamicProgramming_Uniqueness_CandidateSolutions


open KarlinDynamicProgramming.Uniqueness in
theorem solution
    {Ω D : Type*} [TopologicalSpace Ω] [T2Space Ω]
    [TopologicalSpace D] [T2Space D] [CompactSpace D] [Nonempty D]
    (m : Model Ω D) (_hreturns : UniformFiniteReturns m)
    (M : Ω → ℝ) (hM : BellmanSolution m M) (ω : Ω) :
    IsGreatest (Set.range (bellmanAction m M ω)) (M ω) ∧
    (∃ B : D → ℝ,
      (∀ a, IsGreatest (Set.range (bellmanAction m M (m.T a ω))) (B a)) ∧
      IsGreatest (Set.range (fun a => m.L ω a + m.P a * B a)) (M ω)) ∧
    (∃ V : D → ℝ,
      (∀ a, IsGreatest (Set.range (twoStepValue m M ω a)) (V a)) ∧
      IsGreatest (Set.range V) (M ω)) := by
  refine ⟨hM ω, ⟨fun a => M (m.T a ω), fun a => hM _, hM ω⟩, bellmanAction m M ω, ?_, hM ω⟩
  intro a
  obtain ⟨b, hb⟩ := (hM (m.T a ω)).1
  have hexp (c : D) : twoStepValue m M ω a c = m.L ω a + m.P a * bellmanAction m M (m.T a ω) c := by
    unfold twoStepValue bellmanAction
    ring
  constructor
  · exact ⟨b, by rw [hexp, hb]; rfl⟩
  · rintro _ ⟨c, rfl⟩
    rw [hexp]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left ((hM _).2 ⟨c,rfl⟩) (m.weight_pos a).le)


