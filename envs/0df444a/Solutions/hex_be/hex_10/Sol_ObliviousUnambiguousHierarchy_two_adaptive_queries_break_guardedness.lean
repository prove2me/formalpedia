-- Prove2me | solution 1 for ObliviousUnambiguousHierarchy.two_adaptive_queries_break_guardedness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T17:41:36.34841+00:00
-- url     : https://prove2.me/submissions/275923c9-0dd3-484e-8fa9-aa4c56c0c4eb

import Definitions.hex_1e.hex_9d.Def_ObliviousUnambiguousHierarchy_8TES2E

open ObliviousUnambiguousHierarchy

theorem solution :
    ∃ (Prob : PromiseProb) (q1 q2False q2True : BitStr) (M2 : (BitStr → Bool) → Bool),
      (¬InPromise Prob q1) ∧
      (q2False ≠ q2True) ∧
      (∀ O, M2 O = if O q1 then O q2True else !(O q2False)) ∧
      (∀ O1 O2, Consistent Prob O1 → Consistent Prob O2 → M2 O1 = M2 O2) := by
  let q1 : BitStr := [false, false]
  let q2True : BitStr := [true]
  let q2False : BitStr := [false]
  let Prob : PromiseProb := {
    yes := fun z => z = q2True
    no := fun z => z = q2False
    disjoint := fun z ⟨h1, h2⟩ => by
      rw [h1] at h2; simp [q2True, q2False] at h2
  }
  let M2 : (BitStr → Bool) → Bool := fun O => if O q1 then O q2True else !(O q2False)
  refine ⟨Prob, q1, q2False, q2True, M2, ?_, ?_, fun _ => rfl, ?_⟩
  · rintro (h | h)
    · simp [Prob, q1, q2True] at h
    · simp [Prob, q1, q2False] at h
  · intro h; simp [q2False, q2True] at h
  · intro O1 O2 hC1 hC2
    have h1t : O1 q2True = true := hC1.1 q2True rfl
    have h1f : O1 q2False = false := hC1.2 q2False rfl
    have h2t : O2 q2True = true := hC2.1 q2True rfl
    have h2f : O2 q2False = false := hC2.2 q2False rfl
    simp only [M2, h1t, h1f, h2t, h2f]
    cases O1 q1 <;> cases O2 q1 <;> rfl
