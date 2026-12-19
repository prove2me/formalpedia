-- Prove2me | solution 1 for MixedPB.greedy_cc_coverage_bound_tight_for_three
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:17:39.505837+00:00
-- url     : https://prove2.me/submissions/dc2740db-1a0f-48af-b293-cd9791330c69

import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC
import Definitions.hex_ba.hex_4c.Def_MixedPB_Representation
set_option autoImplicit false
open MixedPB

namespace GreedyCCTight3Aux

/-- Membership of voter `i` (of 27) in project `p` (of 6). Projects `0,1,2` are the optimal
blocks `{0..8}`, `{9..17}`, `{18..26}`; project `3` takes three voters from each block,
project `4` two more from each block, project `5` four further voters. -/
def mem (p : Fin 6) (i : Fin 27) : Bool :=
  match p.val with
  | 0 => decide (i.val < 9)
  | 1 => decide (9 ≤ i.val ∧ i.val < 18)
  | 2 => decide (18 ≤ i.val)
  | 3 => decide (i.val % 9 < 3)
  | 4 => decide (i.val % 9 = 3 ∨ i.val % 9 = 4)
  | _ => decide (i.val = 5 ∨ i.val = 6 ∨ i.val = 14 ∨ i.val = 23)

def appr (i : Fin 27) : Finset (Fin 6) := Finset.univ.filter fun p => mem p i = true

noncomputable def I0 : Instance 27 (Fin 6) where
  budget := 3
  approvals := appr
  cost := fun _ => 1
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := fun _ => by norm_num
  support_nonempty := fun p => by
    have : ∀ p : Fin 6, ∃ i : Fin 27, mem p i = true := by decide
    obtain ⟨i, hi⟩ := this p
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [appr, hi]⟩⟩

lemma cost_set (S : Finset (Fin 6)) : costSet I0 S = S.card := by
  unfold costSet; simp [I0]

/-- Number of supporters of `q` unrepresented by `S` (computable form). -/
def cnt (S : Finset (Fin 6)) (q : Fin 6) : ℕ :=
  ((Finset.univ.filter fun i : Fin 27 => q ∈ appr i).filter fun i => appr i ∩ S = ∅).card

lemma score_eq (S : Finset (Fin 6)) (q : Fin 6) : greedyCCScore I0 S q = cnt S q := by
  unfold greedyCCScore cnt supporters; simp [I0]; congr

lemma step_max (S : Finset (Fin 6)) (p : Fin 6) (h : ∀ q, cnt S q ≤ cnt S p) :
    ∀ q, AffordableAt I0 I0.budget S q → greedyCCScore I0 S q ≤ greedyCCScore I0 S p := by
  intro q _
  rw [score_eq, score_eq]; exact_mod_cast h q

lemma run : GreedyCCRun I0 I0.budget ∅ {3, 4, 5} := by
  refine GreedyCCRun.step ∅ _ 3 ⟨0, by simp⟩ ⟨by simp, by rw [cost_set]; simp [I0]⟩
    (step_max _ _ (by decide)) ?_
  have e1 : insert (3 : Fin 6) (∅ : Finset (Fin 6)) = {3} := by decide
  rw [e1]
  refine GreedyCCRun.step {3} _ 4 ⟨3, by decide⟩
    ⟨by decide, by rw [cost_set]; simp [I0]; norm_num⟩ (step_max _ _ (by decide)) ?_
  have e2 : insert (4 : Fin 6) ({3} : Finset (Fin 6)) = {3, 4} := by decide
  rw [e2]
  refine GreedyCCRun.step {3, 4} _ 5 ⟨5, by decide⟩
    ⟨by decide, by rw [cost_set]; simp [I0]; norm_num⟩ (step_max _ _ (by decide)) ?_
  have e3 : insert (5 : Fin 6) ({3, 4} : Finset (Fin 6)) = {3, 4, 5} := by decide
  rw [e3]
  refine GreedyCCRun.stop _ (Or.inl ?_)
  intro p _
  rw [cost_set]
  have : ({3, 4, 5} : Finset (Fin 6)).card = 3 := by decide
  rw [this]; simp [I0]

lemma rep_card (S : Finset (Fin 6)) :
    (representedVoters I0 S).card = (Finset.univ.filter fun i : Fin 27 => (appr i ∩ S).Nonempty).card := by
  rfl

end GreedyCCTight3Aux

open GreedyCCTight3Aux in
theorem solution :
    ∃ (n m : ℕ) (I : Instance n (Fin m)),
      (∀ p, I.cost p = 1) ∧ I.budget = 3 ∧
      ∃ Q O : Finset (Fin m), IsGreedyCCOutcome I I.budget ∅ Q ∧ O.card ≤ 3 ∧
        ((representedVoters I Q).card : ℝ) = (1 - (1 - 1 / (3 : ℝ)) ^ 3) * (representedVoters I O).card := by
  refine ⟨27, 6, I0, fun _ => rfl, rfl, {3, 4, 5}, {0, 1, 2}, run, by decide, ?_⟩
  have h1 : (representedVoters I0 {3, 4, 5}).card = 19 := by rw [rep_card]; decide
  have h2 : (representedVoters I0 {0, 1, 2}).card = 27 := by rw [rep_card]; decide
  rw [h1, h2]
  norm_num
