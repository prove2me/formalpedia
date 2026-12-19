-- Prove2me | solution 1 for MixedPB.mes_not_exhaustive_example
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:08:54.812634+00:00
-- url     : https://prove2.me/submissions/9a811e98-4256-4a4f-a168-a390ff5fce24

import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

namespace MixedPB.MESNotExLemma
open MixedPB

noncomputable def inst : Instance 2 (Fin 1) where
  budget := 2
  approvals := ![{0}, ∅]
  cost := fun _ => 3 / 2
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := by intro _; norm_num
  support_nonempty := by intro p; fin_cases p; decide

lemma s0 : supporters inst 0 = {0} := by simp only [supporters, inst]; decide

end MixedPB.MESNotExLemma

open MixedPB MixedPB.MESNotExLemma in
theorem solution :
    ∃ I : Instance 2 (Fin 1),
      IsCostMESOutcome I ∅ (fun _ => I.budget / 2) ∅ ∧ ¬ ExhaustiveAt I I.budget ∅ := by
  refine ⟨inst, ⟨⟨∅, fun _ => inst.budget / 2⟩, MESRun.refl _, ?_, rfl⟩, ?_⟩
  · intro p _
    have hp : p = 0 := Subsingleton.elim _ _
    subst hp
    simp only [SupporterFunds, s0, Finset.sum_singleton]
    show (2 : ℝ) / 2 < 3 / 2
    norm_num
  · intro h
    have := h 0 (by simp)
    simp only [costSet, Finset.sum_empty] at this
    change (2 : ℝ) < 0 + 3 / 2 at this
    norm_num at this
