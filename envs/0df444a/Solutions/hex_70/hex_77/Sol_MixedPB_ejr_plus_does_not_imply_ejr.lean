-- Prove2me | solution 1 for MixedPB.ejr_plus_does_not_imply_ejr
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:31:46.33294+00:00
-- url     : https://prove2.me/submissions/99be6a36-1d65-410b-bbff-eb71a63382f2

import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants

set_option autoImplicit false

namespace MixedPB
namespace EJRPlusNotEJR

noncomputable def cst : Fin 3 → ℝ := fun p => if p = 2 then 1 / 2 else 1

/-- One voter approving projects `0`, `1` (cost `1`) and `2` (cost `1/2`); budget `2`. -/
noncomputable def I0 : Instance 1 (Fin 3) where
  budget := 2
  approvals := fun _ => Finset.univ
  cost := cst
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := by intro p; unfold cst; split_ifs <;> norm_num
  support_nonempty := by intro p; exact ⟨0, by simp⟩

lemma sat (i : Fin 1) : costSatisfaction I0 i {0, 2} = 3 / 2 := by
  have : ({0, 2} : Finset (Fin 3)) ∩ I0.approvals i = {0, 2} := by simp [I0]
  rw [costSatisfaction, this, costSet, Finset.sum_pair (by decide)]
  simp [I0, cst]; norm_num

end EJRPlusNotEJR
end MixedPB

open MixedPB MixedPB.EJRPlusNotEJR in
theorem solution :
    ∃ (I : Instance 1 (Fin 3)) (Pstar : Finset (Fin 3)),
      costSet I Pstar ≤ I.budget ∧
      ∀ α : ℝ, 1 ≤ α → α < 5 / 4 → EJRPlus I α Pstar ∧ ¬ EJR I α Pstar := by
  refine ⟨I0, {0, 2}, ?_, fun α h1 h2 => ⟨?_, ?_⟩⟩
  · rw [costSet, Finset.sum_pair (by decide)]; simp [I0, cst]; norm_num
  · intro N' hne p hp
    obtain ⟨i, hi⟩ := hne
    refine ⟨i, hi, ?_⟩
    have hp1 : p = 1 := by
      have : p ∉ ({0, 2} : Finset (Fin 3)) := (Finset.mem_sdiff.1 hp).2
      fin_cases p <;> simp_all
    subst hp1
    have hcard : (N'.card : ℝ) ≤ 1 := by
      have := Finset.card_le_univ N'
      simp at this
      exact_mod_cast this
    rw [sat]
    have hc : I0.cost 1 = 1 := by simp [I0, cst]
    have hB : I0.budget = 2 := rfl
    rw [hc, hB]
    simp
    nlinarith
  · intro h
    have hcoh : IsCohesive I0 α {0} {0, 1} := by
      refine ⟨by simp, by intro q _; simp [commonApproved, I0], ?_⟩
      rw [costSet, Finset.sum_pair (by decide)]
      simp [I0, cst]
      linarith
    rcases h {0} {0, 1} hcoh with hsub | ⟨i, -, hi⟩
    · have := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self 1))
      simp at this
    · rw [sat, costSet, Finset.sum_pair (by decide)] at hi
      simp [I0, cst] at hi
      norm_num at hi
