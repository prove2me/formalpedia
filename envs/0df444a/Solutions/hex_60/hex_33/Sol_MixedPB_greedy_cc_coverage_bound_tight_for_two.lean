-- Prove2me | solution 1 for MixedPB.greedy_cc_coverage_bound_tight_for_two
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:46:59.35176+00:00
-- url     : https://prove2.me/submissions/1c042cbf-d542-481f-b1fe-a4943a56066e

import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC
import Definitions.hex_ba.hex_4c.Def_MixedPB_Representation
set_option autoImplicit false
open MixedPB

namespace GreedyCCTight2Aux

/-- Four voters, unit costs, budget 2. Project `0 = {v0,v1}`, `1 = {v2,v3}`, `2 = {v0,v2}`. -/
noncomputable def I0 : Instance 4 (Fin 3) where
  budget := 2
  approvals := ![{0, 2}, {0}, {1, 2}, {1}]
  cost := fun _ => 1
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := fun _ => by norm_num
  support_nonempty := fun p => by
    fin_cases p
    · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
    · exact ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
    · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩

lemma cost_set (S : Finset (Fin 3)) : costSet I0 S = S.card := by
  unfold costSet; simp [I0]

lemma score_le (S : Finset (Fin 3)) (q : Fin 3) :
    greedyCCScore I0 S q ≤ ((supporters I0 q).filter fun i => I0.approvals i ∩ S = ∅).card := by
  unfold greedyCCScore; simp [I0]

lemma run : GreedyCCRun I0 I0.budget ∅ {0, 2} := by
  refine GreedyCCRun.step ∅ _ 2 ⟨0, by simp⟩ ⟨by simp, by rw [cost_set]; simp [I0]⟩ ?_ ?_
  · intro q _
    unfold greedyCCScore
    fin_cases q <;> simp [I0, supporters] <;> decide
  · have e : insert (2 : Fin 3) (∅ : Finset (Fin 3)) = {2} := by decide
    rw [e]
    have e2 : ({0, 2} : Finset (Fin 3)) = insert 0 {2} := by decide
    rw [e2]
    refine GreedyCCRun.step {2} _ 0 ⟨1, by decide⟩ ⟨by decide, by rw [cost_set]; simp [I0]; norm_num⟩ ?_ ?_
    · intro q hq
      unfold greedyCCScore
      fin_cases q <;> simp [I0, supporters] <;> decide
    · refine GreedyCCRun.stop _ (Or.inl ?_)
      intro p hp
      rw [cost_set]
      have : (insert (0 : Fin 3) ({2} : Finset (Fin 3))).card = 2 := by decide
      rw [this]; simp [I0]

end GreedyCCTight2Aux

open GreedyCCTight2Aux in
theorem solution :
    ∃ (n m : ℕ) (I : Instance n (Fin m)),
      (∀ p, I.cost p = 1) ∧ I.budget = 2 ∧
      ∃ Q O : Finset (Fin m), IsGreedyCCOutcome I I.budget ∅ Q ∧ O.card ≤ 2 ∧
        ((representedVoters I Q).card : ℝ) = (1 - (1 - 1 / (2 : ℝ)) ^ 2) * (representedVoters I O).card := by
  refine ⟨4, 3, I0, fun _ => rfl, rfl, {0, 2}, {0, 1}, run, by decide, ?_⟩
  have h1 : representedVoters I0 {0, 2} = {0, 1, 2} := by
    ext i; fin_cases i <;> simp [representedVoters, I0] <;> decide
  have h2 : representedVoters I0 {0, 1} = Finset.univ := by
    ext i; fin_cases i <;> simp [representedVoters, I0] <;> decide
  rw [h1, h2]
  simp
  norm_num
