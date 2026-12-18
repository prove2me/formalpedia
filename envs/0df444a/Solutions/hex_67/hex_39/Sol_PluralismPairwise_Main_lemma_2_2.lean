-- Prove2me | solution 1 for PluralismPairwise.Main.lemma_2_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:11:22.645835+00:00
-- url     : https://prove2.me/submissions/6907428d-0890-43a1-99e6-b3f6298d554a

import Definitions.hex_2a.hex_a6.Def_PluralismPairwise_Main_Core

open PluralismPairwise.Main

theorem solution {X : Type*} [Fintype X] [DecidableEq X] {Y : X → Type*} [∀ x, Fintype (Y x)]
    {I : Type*} [Fintype I] (h : LinkFunction) (beta : ℝ) (hbeta : 0 < beta)
    (phi : RuleAggregator (Rule X Y)) (M : PriorityModel I (Rule X Y))
    (hmodel : IsPriorityModel M) (hnorm : IsNormalized M) (q : Query X Y) :
    (latentState phi M 0 0 q = .prefer ↔ 0 ≤ decisiveness phi M q) ∧
    (latentState phi M 0 0 q = .reverse ↔ decisiveness phi M q < 0) ∧
    latentState phi M 0 0 q ≠ .indifferent ∧
    latentState phi M 0 0 q ≠ .conflict ∧
    zeroResponse h beta phi M q = fun w => match w with
      | .prefer => scaledLink h beta (decisiveness phi M q)
      | .reverse => scaledLink h beta (-decisiveness phi M q)
      | .indifferent | .conflict => 0 := by
  have hr : 0 ≤ valence phi M q := by
    unfold valence directionalMinus directionalPlus
    apply add_nonneg <;> apply Finset.sum_nonneg <;> intro i _ <;>
      exact mul_nonneg (hmodel.1 i) (le_max_right _ _)
  have hr' : ¬ (valence phi M q - 0 < 0) := by linarith
  set k := decisiveness phi M q with hk
  have hk' : ¬ (|k| - 0 * valence phi M q < 0) := by
    have := abs_nonneg k; linarith
  have hls : latentState phi M 0 0 q = if 0 ≤ k then .prefer else .reverse := by
    unfold latentState classify
    rw [if_neg hr', if_neg hk', ← hk]
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hls]; split_ifs with h0 <;> simp [h0]
  · rw [hls]; split_ifs with h0 <;> simp [h0]; linarith
  · rw [hls]; split_ifs <;> simp
  · rw [hls]; split_ifs <;> simp
  · funext w
    have h0 : 0 ≤ valence phi M q - 0 := by linarith
    cases w
    · simp only [zeroResponse, baselineResponse, if_pos h0, ← hk]; simp
    · simp only [zeroResponse, baselineResponse, if_pos h0, ← hk]; simp
    · simp only [zeroResponse, baselineResponse, if_neg hr']
    · simp only [zeroResponse, baselineResponse, if_pos h0, ← hk]
      simp only [zero_mul, sub_zero, scaledLink, mul_neg]
      rw [h.symmetric]; ring
