-- Prove2me | solution 1 for NielsenSemitaLogic.niven_theorem
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T01:21:42.093231+00:00
-- url     : https://prove2.me/submissions/cc1203c2-0c91-4149-b566-57bdcc71aa8d

import Mathlib
import Definitions.hex_eb.hex_01.Def_NS_Niven

open NielsenSemitaLogic

theorem solution : NivenHypothesis := by
  intro α hr hnot q hq n hqn
  apply hnot
  have hpi := Real.pi_pos
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  have hθ : ∃ r : ℚ, α = r * Real.pi := by
    refine ⟨(2 * n : ℚ) / q, ?_⟩
    push_cast
    field_simp
    linarith
  have := niven hθ hr
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this ⊢
  norm_num at this ⊢
  tauto
