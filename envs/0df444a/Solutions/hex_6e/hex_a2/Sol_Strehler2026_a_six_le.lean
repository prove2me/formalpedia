-- Prove2me | solution 1 for Strehler2026.a_six_le
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T09:14:04.073938+00:00
-- url     : https://prove2.me/submissions/db92cef1-0a79-4885-acb0-9f6e336e8ed4

import Definitions.hex_cc.hex_09.Def_Strehler2026_Defs
import Mathlib

namespace Strehler2026

lemma reach6 : ReachIn 23 [({6, 6} : Multiset ℕ), ({5, 5} : Multiset ℕ), ({4, 4} : Multiset ℕ), ({3, 3} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)] [({1, 1} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({3, 3} : Multiset ℕ), ({4, 4} : Multiset ℕ), ({5, 5} : Multiset ℕ), ({6, 6} : Multiset ℕ)] :=
  ReachIn.step (q := [({5, 6} : Multiset ℕ), ({5, 6} : Multiset ℕ), ({4, 4} : Multiset ℕ), ({3, 3} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)])
    ⟨[], [({4, 4} : Multiset ℕ), ({3, 3} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)], 6, 5, 6, 5, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({5, 5} : Multiset ℕ), ({6, 6} : Multiset ℕ), ({4, 4} : Multiset ℕ), ({3, 3} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)])
    ⟨[], [({4, 4} : Multiset ℕ), ({3, 3} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)], 6, 5, 5, 6, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({5, 5} : Multiset ℕ), ({4, 6} : Multiset ℕ), ({4, 6} : Multiset ℕ), ({3, 3} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)])
    ⟨[({5, 5} : Multiset ℕ)], [({3, 3} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)], 6, 4, 6, 4, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({5, 5} : Multiset ℕ), ({4, 6} : Multiset ℕ), ({3, 6} : Multiset ℕ), ({3, 4} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)])
    ⟨[({5, 5} : Multiset ℕ), ({4, 6} : Multiset ℕ)], [({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)], 4, 3, 6, 3, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({5, 5} : Multiset ℕ), ({4, 6} : Multiset ℕ), ({3, 6} : Multiset ℕ), ({2, 3} : Multiset ℕ), ({2, 4} : Multiset ℕ), ({1, 1} : Multiset ℕ)])
    ⟨[({5, 5} : Multiset ℕ), ({4, 6} : Multiset ℕ), ({3, 6} : Multiset ℕ)], [({1, 1} : Multiset ℕ)], 4, 2, 3, 2, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({5, 5} : Multiset ℕ), ({4, 6} : Multiset ℕ), ({2, 3} : Multiset ℕ), ({3, 6} : Multiset ℕ), ({2, 4} : Multiset ℕ), ({1, 1} : Multiset ℕ)])
    ⟨[({5, 5} : Multiset ℕ), ({4, 6} : Multiset ℕ)], [({2, 4} : Multiset ℕ), ({1, 1} : Multiset ℕ)], 6, 2, 3, 3, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({5, 5} : Multiset ℕ), ({2, 4} : Multiset ℕ), ({3, 6} : Multiset ℕ), ({3, 6} : Multiset ℕ), ({2, 4} : Multiset ℕ), ({1, 1} : Multiset ℕ)])
    ⟨[({5, 5} : Multiset ℕ)], [({3, 6} : Multiset ℕ), ({2, 4} : Multiset ℕ), ({1, 1} : Multiset ℕ)], 6, 2, 4, 3, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({2, 5} : Multiset ℕ), ({4, 5} : Multiset ℕ), ({3, 6} : Multiset ℕ), ({3, 6} : Multiset ℕ), ({2, 4} : Multiset ℕ), ({1, 1} : Multiset ℕ)])
    ⟨[], [({3, 6} : Multiset ℕ), ({3, 6} : Multiset ℕ), ({2, 4} : Multiset ℕ), ({1, 1} : Multiset ℕ)], 5, 2, 5, 4, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({2, 5} : Multiset ℕ), ({4, 5} : Multiset ℕ), ({3, 6} : Multiset ℕ), ({2, 3} : Multiset ℕ), ({4, 6} : Multiset ℕ), ({1, 1} : Multiset ℕ)])
    ⟨[({2, 5} : Multiset ℕ), ({4, 5} : Multiset ℕ), ({3, 6} : Multiset ℕ)], [({1, 1} : Multiset ℕ)], 6, 2, 3, 4, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({2, 5} : Multiset ℕ), ({4, 5} : Multiset ℕ), ({2, 3} : Multiset ℕ), ({3, 6} : Multiset ℕ), ({4, 6} : Multiset ℕ), ({1, 1} : Multiset ℕ)])
    ⟨[({2, 5} : Multiset ℕ), ({4, 5} : Multiset ℕ)], [({4, 6} : Multiset ℕ), ({1, 1} : Multiset ℕ)], 6, 2, 3, 3, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({2, 5} : Multiset ℕ), ({2, 4} : Multiset ℕ), ({3, 5} : Multiset ℕ), ({3, 6} : Multiset ℕ), ({4, 6} : Multiset ℕ), ({1, 1} : Multiset ℕ)])
    ⟨[({2, 5} : Multiset ℕ)], [({3, 6} : Multiset ℕ), ({4, 6} : Multiset ℕ), ({1, 1} : Multiset ℕ)], 5, 2, 4, 3, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({2, 5} : Multiset ℕ), ({2, 4} : Multiset ℕ), ({3, 5} : Multiset ℕ), ({3, 6} : Multiset ℕ), ({1, 4} : Multiset ℕ), ({1, 6} : Multiset ℕ)])
    ⟨[({2, 5} : Multiset ℕ), ({2, 4} : Multiset ℕ), ({3, 5} : Multiset ℕ), ({3, 6} : Multiset ℕ)], [], 6, 1, 4, 1, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({2, 5} : Multiset ℕ), ({2, 4} : Multiset ℕ), ({3, 5} : Multiset ℕ), ({1, 3} : Multiset ℕ), ({4, 6} : Multiset ℕ), ({1, 6} : Multiset ℕ)])
    ⟨[({2, 5} : Multiset ℕ), ({2, 4} : Multiset ℕ), ({3, 5} : Multiset ℕ)], [({1, 6} : Multiset ℕ)], 6, 1, 3, 4, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({2, 5} : Multiset ℕ), ({2, 4} : Multiset ℕ), ({3, 5} : Multiset ℕ), ({1, 3} : Multiset ℕ), ({1, 4} : Multiset ℕ), ({6, 6} : Multiset ℕ)])
    ⟨[({2, 5} : Multiset ℕ), ({2, 4} : Multiset ℕ), ({3, 5} : Multiset ℕ), ({1, 3} : Multiset ℕ)], [], 6, 1, 4, 6, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({2, 5} : Multiset ℕ), ({2, 4} : Multiset ℕ), ({1, 3} : Multiset ℕ), ({3, 5} : Multiset ℕ), ({1, 4} : Multiset ℕ), ({6, 6} : Multiset ℕ)])
    ⟨[({2, 5} : Multiset ℕ), ({2, 4} : Multiset ℕ)], [({1, 4} : Multiset ℕ), ({6, 6} : Multiset ℕ)], 5, 1, 3, 3, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({2, 5} : Multiset ℕ), ({2, 4} : Multiset ℕ), ({1, 3} : Multiset ℕ), ({1, 3} : Multiset ℕ), ({4, 5} : Multiset ℕ), ({6, 6} : Multiset ℕ)])
    ⟨[({2, 5} : Multiset ℕ), ({2, 4} : Multiset ℕ), ({1, 3} : Multiset ℕ)], [({6, 6} : Multiset ℕ)], 5, 1, 3, 4, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({2, 5} : Multiset ℕ), ({1, 2} : Multiset ℕ), ({3, 4} : Multiset ℕ), ({1, 3} : Multiset ℕ), ({4, 5} : Multiset ℕ), ({6, 6} : Multiset ℕ)])
    ⟨[({2, 5} : Multiset ℕ)], [({1, 3} : Multiset ℕ), ({4, 5} : Multiset ℕ), ({6, 6} : Multiset ℕ)], 4, 1, 2, 3, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({2, 5} : Multiset ℕ), ({1, 2} : Multiset ℕ), ({1, 3} : Multiset ℕ), ({3, 4} : Multiset ℕ), ({4, 5} : Multiset ℕ), ({6, 6} : Multiset ℕ)])
    ⟨[({2, 5} : Multiset ℕ), ({1, 2} : Multiset ℕ)], [({4, 5} : Multiset ℕ), ({6, 6} : Multiset ℕ)], 4, 1, 3, 3, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({1, 2} : Multiset ℕ), ({2, 5} : Multiset ℕ), ({1, 3} : Multiset ℕ), ({3, 4} : Multiset ℕ), ({4, 5} : Multiset ℕ), ({6, 6} : Multiset ℕ)])
    ⟨[], [({1, 3} : Multiset ℕ), ({3, 4} : Multiset ℕ), ({4, 5} : Multiset ℕ), ({6, 6} : Multiset ℕ)], 5, 1, 2, 2, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({1, 2} : Multiset ℕ), ({1, 2} : Multiset ℕ), ({3, 5} : Multiset ℕ), ({3, 4} : Multiset ℕ), ({4, 5} : Multiset ℕ), ({6, 6} : Multiset ℕ)])
    ⟨[({1, 2} : Multiset ℕ)], [({3, 4} : Multiset ℕ), ({4, 5} : Multiset ℕ), ({6, 6} : Multiset ℕ)], 5, 1, 2, 3, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({1, 2} : Multiset ℕ), ({1, 2} : Multiset ℕ), ({3, 3} : Multiset ℕ), ({4, 5} : Multiset ℕ), ({4, 5} : Multiset ℕ), ({6, 6} : Multiset ℕ)])
    ⟨[({1, 2} : Multiset ℕ), ({1, 2} : Multiset ℕ)], [({4, 5} : Multiset ℕ), ({6, 6} : Multiset ℕ)], 5, 3, 3, 4, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({1, 2} : Multiset ℕ), ({1, 2} : Multiset ℕ), ({3, 3} : Multiset ℕ), ({4, 4} : Multiset ℕ), ({5, 5} : Multiset ℕ), ({6, 6} : Multiset ℕ)])
    ⟨[({1, 2} : Multiset ℕ), ({1, 2} : Multiset ℕ), ({3, 3} : Multiset ℕ)], [({6, 6} : Multiset ℕ)], 5, 4, 4, 5, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({1, 1} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({3, 3} : Multiset ℕ), ({4, 4} : Multiset ℕ), ({5, 5} : Multiset ℕ), ({6, 6} : Multiset ℕ)])
    ⟨[], [({3, 3} : Multiset ℕ), ({4, 4} : Multiset ℕ), ({5, 5} : Multiset ℕ), ({6, 6} : Multiset ℕ)], 2, 1, 1, 2, by decide, by decide, by decide⟩ <|
  ReachIn.refl _


lemma start_six : start 6 = [({6, 6} : Multiset ℕ), ({5, 5} : Multiset ℕ), ({4, 4} : Multiset ℕ), ({3, 3} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)] := by
  decide

lemma goal_six : goal 6 = [({1, 1} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({3, 3} : Multiset ℕ), ({4, 4} : Multiset ℕ), ({5, 5} : Multiset ℕ), ({6, 6} : Multiset ℕ)] := by
  decide

end Strehler2026

open Strehler2026 in
theorem solution : a 6 ≤ 23 := by
  unfold a
  apply Nat.sInf_le
  show ReachIn 23 (start 6) (goal 6)
  rw [start_six, goal_six]
  exact reach6
