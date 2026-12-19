-- Prove2me | solution 1 for P11_SevenPeriodWitness
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T21:12:36.860486+00:00
-- url     : https://prove2.me/submissions/23bd19bf-4f37-4e07-87a3-33bcd5291522

import Definitions.hex_48.hex_24.Def_P11_SevenPeriodWitnessModel

open SevenExtensionsWitness

theorem solution : SevenExtensionsWitness.Statement := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro m hm
  simp only [periods, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h | h | h | h | h <;> subst m <;> decide

#print axioms solution
