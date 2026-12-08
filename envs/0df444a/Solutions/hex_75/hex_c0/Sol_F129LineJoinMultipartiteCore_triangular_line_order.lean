-- Prove2me | solution 1 for F129LineJoinMultipartiteCore.triangular_line_order
-- status  : ACCEPTED   (prove)
-- author  : @Secousses
-- created : 2026-12-08T20:29:17.399424+00:00
-- url     : https://prove2.me/submissions/913d1090-f188-4e7b-ab6c-ee583ec81de1

import Mathlib.Tactic.Ring

theorem solution (a : Nat) (ha : 1 <= a) :
    a * (a - 1) + a = a * a := by
  obtain ⟨k, rfl⟩ : ∃ k, a = k + 1 := ⟨a - 1, by omega⟩
  simp
  ring
