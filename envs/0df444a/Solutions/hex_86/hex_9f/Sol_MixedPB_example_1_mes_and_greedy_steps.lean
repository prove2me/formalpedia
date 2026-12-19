-- Prove2me | solution 1 for MixedPB.example_1_mes_and_greedy_steps
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:44:13.019756+00:00
-- url     : https://prove2.me/submissions/a5451735-590e-4066-973b-1ff23b98c4b5

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

namespace MixedPB.Example1FullLemma
open MixedPB

variable (I : Instance 5 (Fin 6))

lemma rate_lower (μ : Fin 6 → ℝ) (s : MESState 5 (Fin 6)) (q : Fin 6)
    (σ : ℝ) (h : MESRate I μ s q σ) :
    I.cost q ≤ (supporters I q).card * (σ * μ q) := by
  obtain ⟨_, hsum⟩ := h
  calc I.cost q = ∑ i ∈ supporters I q, min (s.remaining i) (σ * μ q) := hsum.symm
    _ ≤ ∑ i ∈ supporters I q, σ * μ q := Finset.sum_le_sum fun i _ => min_le_right _ _
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]

end MixedPB.Example1FullLemma

open MixedPB MixedPB.Example1FullLemma in
theorem solution (I : Instance 5 (Fin 6)) (hB : I.budget = 100)
    (hc : I.cost = ![28, 12, 45, 12, 8, 6])
    (hA : I.approvals = ![{0, 3, 5}, {0, 2, 3}, {0, 2, 3, 4}, {0, 1, 2, 4}, {1, 2}]) :
    (∃ s : MESState 5 (Fin 6), MESRun I I.cost ⟨∅, fun _ => I.budget / 2 / 5⟩ s ∧
      MESTerminal I s ∧ s.chosen = {0, 1} ∧ s.remaining = ![3, 3, 3, 0, 1]) ∧
    IsGreedyOutcome I .standard 90 {0, 1} {0, 1, 2} ∧
    (∀ T, IsGreedyOutcome I .standard 90 {0, 1} T → T = {0, 1, 2}) := by
  have s0 : supporters I 0 = {0, 1, 2, 3} := by simp only [supporters, hA]; decide
  have s1 : supporters I 1 = {3, 4} := by simp only [supporters, hA]; decide
  have s2 : supporters I 2 = {1, 2, 3, 4} := by simp only [supporters, hA]; decide
  have s3 : supporters I 3 = {0, 1, 2} := by simp only [supporters, hA]; decide
  have s4 : supporters I 4 = {2, 3} := by simp only [supporters, hA]; decide
  have s5 : supporters I 5 = {0} := by simp only [supporters, hA]; decide
  have c0 : I.cost 0 = 28 := by rw [hc]; rfl
  have c1 : I.cost 1 = 12 := by rw [hc]; rfl
  have c2 : I.cost 2 = 45 := by rw [hc]; rfl
  have c3 : I.cost 3 = 12 := by rw [hc]; rfl
  have c4 : I.cost 4 = 8 := by rw [hc]; rfl
  have c5 : I.cost 5 = 6 := by rw [hc]; rfl
  have hcpos := I.cost_pos
  have fin6 : ∀ q : Fin 6, q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 := by decide
  have fin5 : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by decide
  have hcardN : ∀ q : Fin 6, (supporters I q).card ≤ 4 := by
    intro q
    rcases fin6 q with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [s0]; rfl
    · rw [s1]; decide
    · rw [s2]; rfl
    · rw [s3]; decide
    · rw [s4]; decide
    · rw [s5]; decide
  have hcard : ∀ q : Fin 6, ((supporters I q).card : ℝ) ≤ 4 := fun q => by
    exact_mod_cast hcardN q
  have hb : I.budget / 2 / 5 = 10 := by rw [hB]; norm_num
  set st0 : MESState 5 (Fin 6) := ⟨∅, fun _ => I.budget / 2 / 5⟩ with hst0
  set st1 := mesNext I I.cost st0 0 (1 / 4) with hst1
  set st2 := mesNext I I.cost st1 1 (3 / 4) with hst2
  have r1 : st1.remaining = ![3, 3, 3, 3, 10] := by
    funext i
    simp only [hst1, mesNext, hst0, s0, c0, hb]
    rcases fin5 i with rfl | rfl | rfl | rfl | rfl <;> simp <;> norm_num
  have ch1 : st1.chosen = {0} := by simp [hst1, mesNext, hst0]
  have r2 : st2.remaining = ![3, 3, 3, 0, 1] := by
    funext i
    simp only [hst2, mesNext, r1, s1, c1]
    rcases fin5 i with rfl | rfl | rfl | rfl | rfl <;> simp <;> norm_num
  have ch2 : st2.chosen = {0, 1} := by
    simp only [hst2, mesNext, ch1]; decide
  -- step 1: p₁ (index 0) at rate 1/4
  have sel1 : MESSelects I I.cost st0 0 (1 / 4) := by
    have k0 : ({0, 1, 2, 3} : Finset (Fin 5)).card = 4 := rfl
    refine ⟨⟨by simp [hst0], ?_⟩, ⟨⟨by norm_num, ?_⟩, fun q hq => ?_⟩, fun q σ _ hσ => ?_⟩
    · simp only [SupporterFunds, hst0, s0, hb, c0, Finset.sum_const, nsmul_eq_mul, k0]; norm_num
    · simp only [hst0, s0, hb, c0, Finset.sum_const, nsmul_eq_mul, k0]; norm_num
    · have := rate_lower I I.cost st0 0 q hq
      rw [s0, c0, k0] at this; push_cast at this; linarith
    · have h := rate_lower I I.cost st0 q σ hσ.1
      have hσ0 := hσ.1.1
      have hq := hcpos q
      have h4 := hcard q
      nlinarith [mul_le_mul_of_nonneg_right h4 (mul_nonneg hσ0 hq.le)]
  -- step 2: p₂ (index 1) at rate 3/4
  have sel2 : MESSelects I I.cost st1 1 (3 / 4) := by
    have least : IsLeastMESRate I I.cost st1 1 (3 / 4) := by
      refine ⟨⟨by norm_num, ?_⟩, fun σ hσ => ?_⟩
      · simp [r1, s1, c1, Finset.sum_insert]; norm_num
      · obtain ⟨hσ0, hsum⟩ := hσ
        simp [r1, s1, c1, Finset.sum_insert] at hsum
        by_contra hlt
        push Not at hlt
        have e1 : min (3 : ℝ) (σ * 12) ≤ 3 := min_le_left _ _
        have e2 : min (10 : ℝ) (σ * 12) ≤ σ * 12 := min_le_right _ _
        linarith
    refine ⟨⟨by simp [ch1], ?_⟩, least, fun q σ hq hσ => ?_⟩
    · simp [SupporterFunds, r1, s1, c1, Finset.sum_insert]; norm_num
    · obtain ⟨hqn, hqf⟩ := hq
      rw [ch1] at hqn
      rcases fin6 q with rfl | rfl | rfl | rfl | rfl | rfl
      · simp at hqn
      · exact least.2 σ hσ.1
      all_goals
        simp [SupporterFunds, r1, s2, s3, s4, s5, c2, c3, c4, c5, Finset.sum_insert] at hqf
        try norm_num at hqf
  refine ⟨⟨st2, MESRun.step st0 st1 st2 0 (1 / 4) sel1 rfl
      (MESRun.step st1 st2 st2 1 (3 / 4) sel2 rfl (MESRun.refl _)), ?_, ch2, r2⟩, ?_, ?_⟩
  · intro p hp
    rw [ch2] at hp
    rcases fin6 p with rfl | rfl | rfl | rfl | rfl | rfl
    · simp at hp
    · simp at hp
    all_goals (simp [SupporterFunds, r2, s2, s3, s4, s5, c2, c3, c4, c5, Finset.sum_insert]; norm_num)
  · -- Greedy(90, {p₁,p₂}) selects p₃ and stops
    unfold IsGreedyOutcome
    have e : ({0, 1, 2} : Finset (Fin 6)) = insert 2 {0, 1} := by decide
    rw [e]
    refine GreedyRun.step_standard _ _ 2 rfl ⟨⟨by decide, ?_⟩, fun q _ => ?_⟩ (GreedyRun.stop _ ?_)
    · simp [costSet, c0, c1, c2]; norm_num
    · rw [s2, show ({1, 2, 3, 4} : Finset (Fin 5)).card = 4 from rfl]
      exact hcardN q
    · intro r hr
      rcases fin6 r with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [costSet, Finset.sum_insert, c0, c1, c2, c3, c4, c5] <;> norm_num
  · intro T hT
    unfold IsGreedyOutcome at hT
    cases hT with
    | stop _ hex =>
      have := hex 2 (by decide)
      simp [costSet, c0, c1, c2] at this; norm_num at this
    | stop_early _ _ hv _ _ => exact absurd hv (by decide)
    | step_early _ _ _ hv _ _ _ => exact absurd hv (by decide)
    | step_standard _ _ p _ hmax hrest =>
      obtain ⟨⟨hpS, hpaff⟩, hpmax⟩ := hmax
      have hp2 : p = 2 := by
        have h3aff : AffordableAt I 90 {0, 1} 2 := ⟨by decide, by
          simp [costSet, c0, c1, c2]; norm_num⟩
        have := hpmax 2 h3aff
        rcases fin6 p with rfl | rfl | rfl | rfl | rfl | rfl
        · simp at hpS
        · simp at hpS
        · rfl
        · rw [s2, s3] at this; exact absurd this (by decide)
        · rw [s2, s4] at this; exact absurd this (by decide)
        · rw [s2, s5] at this; exact absurd this (by decide)
      subst hp2
      cases hrest with
      | stop _ _ => decide
      | stop_early _ _ hv _ _ => exact absurd hv (by decide)
      | step_early _ _ _ hv _ _ _ => exact absurd hv (by decide)
      | step_standard _ _ r _ hmax2 _ =>
        obtain ⟨⟨hrS, hraff⟩, _⟩ := hmax2
        rcases fin6 r with rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all [costSet, Finset.sum_insert, c0, c1, c2, c3, c4, c5] <;>
          norm_num at hraff
