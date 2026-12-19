-- Prove2me | solution 1 for MixedPB.greedy_cc_fails_alpha_ejr_plus_for_every_alpha
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:19:49.09669+00:00
-- url     : https://prove2.me/submissions/07acd71e-0ab2-4e8e-b886-3d0c7c9dbd7f

import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus

set_option autoImplicit false

open MixedPB

namespace GCCFail

/-- One voter approving two projects of cost `ε`; budget `1`. -/
noncomputable def inst (ε : ℝ) (hε : 0 < ε) : Instance 1 (Fin 2) where
  budget := 1
  approvals := fun _ => Finset.univ
  cost := fun _ => ε
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := fun _ => hε
  support_nonempty := fun _ => ⟨0, by simp⟩

end GCCFail

open GCCFail in
theorem solution (α : ℝ) (hα : 0 < α) :
    ∃ (n m : ℕ) (I : Instance n (Fin m)),
      (∃ Q, IsGreedyCCOutcome I I.budget ∅ Q) ∧
      ∀ Q, IsGreedyCCOutcome I I.budget ∅ Q → ¬ EJRPlus I α Q := by
  set ε := min α 1 / 2 with hεdef
  have hε : 0 < ε := by positivity
  have hε1 : ε ≤ 1 / 2 := by rw [hεdef]; linarith [min_le_right α 1]
  have hεα : 2 * ε ≤ α := by rw [hεdef]; linarith [min_le_left α 1]
  have hb : (inst ε hε).budget = 1 := rfl
  have hc0 : ∀ p, (inst ε hε).cost p = ε := fun _ => rfl
  have hcs : ∀ S : Finset (Fin 2), costSet (inst ε hε) S = S.card * ε := by
    intro S; simp [costSet, inst]
  -- every run from ∅ ends in a singleton
  have key : ∀ S T, GreedyCCRun (inst ε hε) 1 S T → S = ∅ → T.card = 1 := by
    intro S T h
    cases h with
    | stop _ hstop =>
        intro hS; subst hS
        rcases hstop with hex | hall
        · have := hex 0 (by simp); rw [hcs, hc0] at this; simp at this; linarith
        · obtain ⟨x, hx⟩ := hall 0; simp at hx
    | step _ _ p _ _ _ hrest =>
        intro hS; subst hS
        simp only [insert_empty_eq] at hrest
        cases hrest with
        | stop _ _ => simp
        | step _ _ q hunrep _ _ _ =>
            exfalso
            obtain ⟨i, hi⟩ := hunrep
            simp [inst] at hi
  refine ⟨1, 2, inst ε hε, ⟨{0}, ?_⟩, ?_⟩
  · rw [hb]
    refine GreedyCCRun.step ∅ {0} 0 ⟨0, by simp⟩ ⟨by simp, by rw [hcs, hc0]; simp; linarith⟩ ?_ ?_
    · intro q _
      fin_cases q <;> simp [greedyCCScore, supporters, inst]
    · simp only [insert_empty_eq]
      exact GreedyCCRun.stop _ (Or.inr fun i => ⟨0, by simp [inst]⟩)
  · intro Q hQ hEJR
    rw [hb] at hQ
    have hcard := key ∅ Q hQ rfl
    obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hcard
    -- the other project
    set q : Fin 2 := if p = 0 then 1 else 0 with hq
    have hqp : q ≠ p := by rw [hq]; split_ifs with h <;> simp [h]; omega
    have hcommon : q ∈ commonApproved (inst ε hε) {0} \ {p} := by
      simp [commonApproved, inst, hqp]
    obtain ⟨i, _, hlt⟩ := hEJR {0} (by simp) q hcommon
    have hsat : costSatisfaction (inst ε hε) i {p} = ε := by
      simp [costSatisfaction, costSet, inst]
    have hc : (inst ε hε).cost q = ε := rfl
    rw [hsat, hc, hb] at hlt
    norm_num at hlt
    linarith
