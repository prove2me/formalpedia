-- Prove2me | solution 1 for MixedPB.ejr1_does_not_imply_ejr_plus
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:29:46.866694+00:00
-- url     : https://prove2.me/submissions/6c6241ab-f9d9-4ac3-b8fc-6d067a12173e

import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants

set_option autoImplicit false

namespace MixedPB
namespace EJR1Strict

noncomputable def cst : Fin 2 → ℝ := fun p => if p = 0 then 1 / 2 else 2

/-- One voter approving project `0` (cost `1/2`) and project `1` (cost `2`); budget `1`. -/
noncomputable def I0 : Instance 1 (Fin 2) where
  budget := 1
  approvals := fun _ => Finset.univ
  cost := cst
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := by intro p; unfold cst; split_ifs <;> norm_num
  support_nonempty := by intro p; exact ⟨0, by simp⟩

lemma sat_empty (i : Fin 1) : costSatisfaction I0 i ∅ = 0 := by
  simp [costSatisfaction, costSet]

end EJR1Strict
end MixedPB

open MixedPB MixedPB.EJR1Strict in
theorem solution :
    ∃ (I : Instance 1 (Fin 2)) (Pstar : Finset (Fin 2)),
      ∀ α : ℝ, 1 / 2 ≤ α → α < 2 →
        EJR1 I α Pstar ∧ ¬ EJRPlus I α Pstar ∧ ¬ EJR I α Pstar := by
  refine ⟨I0, ∅, fun α h1 h2 => ⟨?_, ?_, ?_⟩⟩
  · rintro N' T ⟨hne, -, hcost⟩
    right
    obtain ⟨i, hi⟩ := hne
    refine ⟨i, hi, 1, by simp [I0], ?_⟩
    have hcard : (N'.card : ℝ) ≤ 1 := by
      have := Finset.card_le_univ N'
      simp at this
      exact_mod_cast this
    rw [sat_empty]
    have hb : I0.cost 1 = 2 := by simp [I0, cst]
    have hB : I0.budget = 1 := rfl
    rw [hb]
    rw [hB] at hcost
    simp at hcost
    nlinarith
  · intro h
    obtain ⟨i, -, hi⟩ := h {0} (by simp) 0 (by simp [commonApproved, I0])
    rw [sat_empty] at hi
    simp [I0, cst] at hi
    linarith
  · intro h
    have hcoh : IsCohesive I0 α {0} {0} := by
      refine ⟨by simp, by simp [commonApproved, I0], ?_⟩
      simp [costSet, I0, cst]
      linarith
    rcases h {0} {0} hcoh with hsub | ⟨i, -, hi⟩
    · simp at hsub
    · rw [sat_empty] at hi
      simp [costSet, I0, cst] at hi
      linarith
