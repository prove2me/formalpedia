-- Prove2me | solution 1 for MixedPB.ejr_k_succ_does_not_imply_ejr_k
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:33:49.090517+00:00
-- url     : https://prove2.me/submissions/bba1f0d7-809a-40a2-92ef-b9738bcdc10f

import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants

set_option autoImplicit false

namespace MixedPB
namespace EJRkStrict

/-- One voter, `k+1` unit-cost projects all approved, budget `k + 1/2`. -/
noncomputable def I0 (k : ℕ) : Instance 1 (Fin (k + 1)) where
  budget := k + 1 / 2
  approvals := fun _ => Finset.univ
  cost := fun _ => 1
  n_pos := by norm_num
  budget_pos := by positivity
  cost_pos := by intro p; norm_num
  support_nonempty := by intro p; exact ⟨0, by simp⟩

lemma costSet_eq (k : ℕ) (T : Finset (Fin (k + 1))) : costSet (I0 k) T = T.card := by
  simp [costSet, I0]

end EJRkStrict
end MixedPB

open MixedPB MixedPB.EJRkStrict in
theorem solution (k : ℕ) :
    ∃ (I : Instance 1 (Fin (k + 1))) (Pstar : Finset (Fin (k + 1))),
      EJRk I 1 (k + 1) Pstar ∧ ¬ EJRk I 1 k Pstar := by
  refine ⟨I0 k, ∅, ?_, ?_⟩
  · rintro N' T ⟨hne, -, hcost⟩
    left
    have hcard : (N'.card : ℝ) ≤ 1 := by
      have := Finset.card_le_univ N'
      simp at this
      exact_mod_cast this
    rw [costSet_eq] at hcost
    have hB : (I0 k).budget = k + 1 / 2 := rfl
    rw [hB] at hcost
    have hT : (T.card : ℝ) ≤ k + 1 / 2 := by
      have h0 : (0 : ℝ) ≤ k + 1 / 2 := by positivity
      simp at hcost
      nlinarith
    have hT' : T.card ≤ k := by
      by_contra h
      push Not at h
      have : ((k + 1 : ℕ) : ℝ) ≤ T.card := by exact_mod_cast h
      push_cast at this
      linarith
    simp
    omega
  · intro h
    set T : Finset (Fin (k + 1)) := Finset.univ.filter (fun p => p.val < k) with hTdef
    have hTcard : T.card = k := by
      rw [hTdef, Fin.card_filter_val_lt]; omega
    have hcoh : IsCohesive (I0 k) 1 {0} T := by
      refine ⟨by simp, by intro q _; simp [commonApproved, I0], ?_⟩
      rw [costSet_eq, hTcard]
      simp [I0]
    rcases h {0} T hcoh with hlt | ⟨i, -, Q, -, hQ, hlt⟩
    · simp [hTcard] at hlt
    · rw [costSet_eq, costSet_eq, hTcard] at hlt
      simp [costSatisfaction, costSet] at hlt
      have : (Q.card : ℝ) ≤ k := by exact_mod_cast hQ
      linarith
