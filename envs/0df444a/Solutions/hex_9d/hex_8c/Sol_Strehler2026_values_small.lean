-- Prove2me | solution 1 for Strehler2026.values_small
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T09:28:31.176188+00:00
-- url     : https://prove2.me/submissions/e9423b56-6b99-4b31-986c-b7c65143c290

import Definitions.hex_cc.hex_09.Def_Strehler2026_Defs
import Theorems.hex_0d.hex_16.Thm_Strehler2026_lower_bound
import Mathlib

namespace Strehler2026

lemma reach2 : ReachIn 2 (start 2) (goal 2) := by
  rw [show start 2 = [({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)] by decide, show goal 2 = [({1, 1} : Multiset ℕ), ({2, 2} : Multiset ℕ)] by decide]
  exact
  ReachIn.step (q := [({1, 2} : Multiset ℕ), ({1, 2} : Multiset ℕ)])
    ⟨[], [], 2, 1, 2, 1, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({1, 1} : Multiset ℕ), ({2, 2} : Multiset ℕ)])
    ⟨[], [], 2, 1, 1, 2, by decide, by decide, by decide⟩ <|
  ReachIn.refl _

lemma reach3 : ReachIn 5 (start 3) (goal 3) := by
  rw [show start 3 = [({3, 3} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)] by decide, show goal 3 = [({1, 1} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({3, 3} : Multiset ℕ)] by decide]
  exact
  ReachIn.step (q := [({2, 3} : Multiset ℕ), ({2, 3} : Multiset ℕ), ({1, 1} : Multiset ℕ)])
    ⟨[], [({1, 1} : Multiset ℕ)], 3, 2, 3, 2, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({2, 3} : Multiset ℕ), ({1, 2} : Multiset ℕ), ({1, 3} : Multiset ℕ)])
    ⟨[({2, 3} : Multiset ℕ)], [], 3, 1, 2, 1, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({1, 2} : Multiset ℕ), ({2, 3} : Multiset ℕ), ({1, 3} : Multiset ℕ)])
    ⟨[], [({1, 3} : Multiset ℕ)], 3, 1, 2, 2, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({1, 2} : Multiset ℕ), ({1, 2} : Multiset ℕ), ({3, 3} : Multiset ℕ)])
    ⟨[({1, 2} : Multiset ℕ)], [], 3, 1, 2, 3, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({1, 1} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({3, 3} : Multiset ℕ)])
    ⟨[], [({3, 3} : Multiset ℕ)], 2, 1, 1, 2, by decide, by decide, by decide⟩ <|
  ReachIn.refl _

lemma reach4 : ReachIn 10 (start 4) (goal 4) := by
  rw [show start 4 = [({4, 4} : Multiset ℕ), ({3, 3} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)] by decide, show goal 4 = [({1, 1} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({3, 3} : Multiset ℕ), ({4, 4} : Multiset ℕ)] by decide]
  exact
  ReachIn.step (q := [({3, 4} : Multiset ℕ), ({3, 4} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)])
    ⟨[], [({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)], 4, 3, 4, 3, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({3, 4} : Multiset ℕ), ({2, 3} : Multiset ℕ), ({2, 4} : Multiset ℕ), ({1, 1} : Multiset ℕ)])
    ⟨[({3, 4} : Multiset ℕ)], [({1, 1} : Multiset ℕ)], 4, 2, 3, 2, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({2, 3} : Multiset ℕ), ({3, 4} : Multiset ℕ), ({2, 4} : Multiset ℕ), ({1, 1} : Multiset ℕ)])
    ⟨[], [({2, 4} : Multiset ℕ), ({1, 1} : Multiset ℕ)], 4, 2, 3, 3, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({2, 3} : Multiset ℕ), ({2, 3} : Multiset ℕ), ({4, 4} : Multiset ℕ), ({1, 1} : Multiset ℕ)])
    ⟨[({2, 3} : Multiset ℕ)], [({1, 1} : Multiset ℕ)], 4, 2, 3, 4, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({2, 3} : Multiset ℕ), ({2, 3} : Multiset ℕ), ({1, 4} : Multiset ℕ), ({1, 4} : Multiset ℕ)])
    ⟨[({2, 3} : Multiset ℕ), ({2, 3} : Multiset ℕ)], [], 4, 1, 4, 1, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({2, 3} : Multiset ℕ), ({1, 2} : Multiset ℕ), ({3, 4} : Multiset ℕ), ({1, 4} : Multiset ℕ)])
    ⟨[({2, 3} : Multiset ℕ)], [({1, 4} : Multiset ℕ)], 3, 1, 2, 4, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({1, 2} : Multiset ℕ), ({2, 3} : Multiset ℕ), ({3, 4} : Multiset ℕ), ({1, 4} : Multiset ℕ)])
    ⟨[], [({3, 4} : Multiset ℕ), ({1, 4} : Multiset ℕ)], 3, 1, 2, 2, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({1, 2} : Multiset ℕ), ({2, 3} : Multiset ℕ), ({1, 3} : Multiset ℕ), ({4, 4} : Multiset ℕ)])
    ⟨[({1, 2} : Multiset ℕ), ({2, 3} : Multiset ℕ)], [], 4, 1, 3, 4, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({1, 2} : Multiset ℕ), ({1, 2} : Multiset ℕ), ({3, 3} : Multiset ℕ), ({4, 4} : Multiset ℕ)])
    ⟨[({1, 2} : Multiset ℕ)], [({4, 4} : Multiset ℕ)], 3, 1, 2, 3, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({1, 1} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({3, 3} : Multiset ℕ), ({4, 4} : Multiset ℕ)])
    ⟨[], [({3, 3} : Multiset ℕ), ({4, 4} : Multiset ℕ)], 2, 1, 1, 2, by decide, by decide, by decide⟩ <|
  ReachIn.refl _

lemma reach5 : ReachIn 15 (start 5) (goal 5) := by
  rw [show start 5 = [({5, 5} : Multiset ℕ), ({4, 4} : Multiset ℕ), ({3, 3} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)] by decide, show goal 5 = [({1, 1} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({3, 3} : Multiset ℕ), ({4, 4} : Multiset ℕ), ({5, 5} : Multiset ℕ)] by decide]
  exact
  ReachIn.step (q := [({4, 5} : Multiset ℕ), ({4, 5} : Multiset ℕ), ({3, 3} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)])
    ⟨[], [({3, 3} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)], 5, 4, 5, 4, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({4, 5} : Multiset ℕ), ({3, 4} : Multiset ℕ), ({3, 5} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)])
    ⟨[({4, 5} : Multiset ℕ)], [({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)], 5, 3, 4, 3, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({3, 4} : Multiset ℕ), ({4, 5} : Multiset ℕ), ({3, 5} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)])
    ⟨[], [({3, 5} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)], 5, 3, 4, 4, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({3, 4} : Multiset ℕ), ({4, 5} : Multiset ℕ), ({2, 3} : Multiset ℕ), ({2, 5} : Multiset ℕ), ({1, 1} : Multiset ℕ)])
    ⟨[({3, 4} : Multiset ℕ), ({4, 5} : Multiset ℕ)], [({1, 1} : Multiset ℕ)], 5, 2, 3, 2, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({3, 4} : Multiset ℕ), ({2, 4} : Multiset ℕ), ({3, 5} : Multiset ℕ), ({2, 5} : Multiset ℕ), ({1, 1} : Multiset ℕ)])
    ⟨[({3, 4} : Multiset ℕ)], [({2, 5} : Multiset ℕ), ({1, 1} : Multiset ℕ)], 5, 2, 4, 3, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({3, 4} : Multiset ℕ), ({2, 4} : Multiset ℕ), ({3, 5} : Multiset ℕ), ({1, 2} : Multiset ℕ), ({1, 5} : Multiset ℕ)])
    ⟨[({3, 4} : Multiset ℕ), ({2, 4} : Multiset ℕ), ({3, 5} : Multiset ℕ)], [], 5, 1, 2, 1, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({3, 4} : Multiset ℕ), ({2, 4} : Multiset ℕ), ({1, 3} : Multiset ℕ), ({2, 5} : Multiset ℕ), ({1, 5} : Multiset ℕ)])
    ⟨[({3, 4} : Multiset ℕ), ({2, 4} : Multiset ℕ)], [({1, 5} : Multiset ℕ)], 5, 1, 3, 2, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({3, 4} : Multiset ℕ), ({1, 2} : Multiset ℕ), ({3, 4} : Multiset ℕ), ({2, 5} : Multiset ℕ), ({1, 5} : Multiset ℕ)])
    ⟨[({3, 4} : Multiset ℕ)], [({2, 5} : Multiset ℕ), ({1, 5} : Multiset ℕ)], 4, 1, 2, 3, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({1, 3} : Multiset ℕ), ({2, 4} : Multiset ℕ), ({3, 4} : Multiset ℕ), ({2, 5} : Multiset ℕ), ({1, 5} : Multiset ℕ)])
    ⟨[], [({3, 4} : Multiset ℕ), ({2, 5} : Multiset ℕ), ({1, 5} : Multiset ℕ)], 4, 1, 3, 2, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({1, 3} : Multiset ℕ), ({2, 4} : Multiset ℕ), ({3, 4} : Multiset ℕ), ({1, 2} : Multiset ℕ), ({5, 5} : Multiset ℕ)])
    ⟨[({1, 3} : Multiset ℕ), ({2, 4} : Multiset ℕ), ({3, 4} : Multiset ℕ)], [], 5, 1, 2, 5, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({1, 3} : Multiset ℕ), ({2, 4} : Multiset ℕ), ({1, 3} : Multiset ℕ), ({2, 4} : Multiset ℕ), ({5, 5} : Multiset ℕ)])
    ⟨[({1, 3} : Multiset ℕ), ({2, 4} : Multiset ℕ)], [({5, 5} : Multiset ℕ)], 4, 1, 3, 2, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({1, 3} : Multiset ℕ), ({1, 2} : Multiset ℕ), ({3, 4} : Multiset ℕ), ({2, 4} : Multiset ℕ), ({5, 5} : Multiset ℕ)])
    ⟨[({1, 3} : Multiset ℕ)], [({2, 4} : Multiset ℕ), ({5, 5} : Multiset ℕ)], 4, 1, 2, 3, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({1, 1} : Multiset ℕ), ({2, 3} : Multiset ℕ), ({3, 4} : Multiset ℕ), ({2, 4} : Multiset ℕ), ({5, 5} : Multiset ℕ)])
    ⟨[], [({3, 4} : Multiset ℕ), ({2, 4} : Multiset ℕ), ({5, 5} : Multiset ℕ)], 3, 1, 1, 2, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({1, 1} : Multiset ℕ), ({2, 3} : Multiset ℕ), ({2, 3} : Multiset ℕ), ({4, 4} : Multiset ℕ), ({5, 5} : Multiset ℕ)])
    ⟨[({1, 1} : Multiset ℕ), ({2, 3} : Multiset ℕ)], [({5, 5} : Multiset ℕ)], 4, 2, 3, 4, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({1, 1} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({3, 3} : Multiset ℕ), ({4, 4} : Multiset ℕ), ({5, 5} : Multiset ℕ)])
    ⟨[({1, 1} : Multiset ℕ)], [({4, 4} : Multiset ℕ), ({5, 5} : Multiset ℕ)], 3, 2, 2, 3, by decide, by decide, by decide⟩ <|
  ReachIn.refl _

lemma reach7 : ReachIn 31 (start 7) (goal 7) := by
  rw [show start 7 = [({7, 7} : Multiset ℕ), ({6, 6} : Multiset ℕ), ({5, 5} : Multiset ℕ), ({4, 4} : Multiset ℕ), ({3, 3} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)] by decide, show goal 7 = [({1, 1} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({3, 3} : Multiset ℕ), ({4, 4} : Multiset ℕ), ({5, 5} : Multiset ℕ), ({6, 6} : Multiset ℕ), ({7, 7} : Multiset ℕ)] by decide]
  exact
  ReachIn.step (q := [({6, 7} : Multiset ℕ), ({6, 7} : Multiset ℕ), ({5, 5} : Multiset ℕ), ({4, 4} : Multiset ℕ), ({3, 3} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)])
    ⟨[], [({5, 5} : Multiset ℕ), ({4, 4} : Multiset ℕ), ({3, 3} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)], 7, 6, 7, 6, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({6, 7} : Multiset ℕ), ({5, 6} : Multiset ℕ), ({5, 7} : Multiset ℕ), ({4, 4} : Multiset ℕ), ({3, 3} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)])
    ⟨[({6, 7} : Multiset ℕ)], [({4, 4} : Multiset ℕ), ({3, 3} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)], 7, 5, 6, 5, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({5, 6} : Multiset ℕ), ({6, 7} : Multiset ℕ), ({5, 7} : Multiset ℕ), ({4, 4} : Multiset ℕ), ({3, 3} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)])
    ⟨[], [({5, 7} : Multiset ℕ), ({4, 4} : Multiset ℕ), ({3, 3} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)], 7, 5, 6, 6, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({5, 6} : Multiset ℕ), ({5, 6} : Multiset ℕ), ({7, 7} : Multiset ℕ), ({4, 4} : Multiset ℕ), ({3, 3} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)])
    ⟨[({5, 6} : Multiset ℕ)], [({4, 4} : Multiset ℕ), ({3, 3} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)], 7, 5, 6, 7, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({5, 6} : Multiset ℕ), ({5, 6} : Multiset ℕ), ({4, 7} : Multiset ℕ), ({4, 7} : Multiset ℕ), ({3, 3} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)])
    ⟨[({5, 6} : Multiset ℕ), ({5, 6} : Multiset ℕ)], [({3, 3} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)], 7, 4, 7, 4, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({5, 6} : Multiset ℕ), ({5, 6} : Multiset ℕ), ({4, 7} : Multiset ℕ), ({3, 4} : Multiset ℕ), ({3, 7} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)])
    ⟨[({5, 6} : Multiset ℕ), ({5, 6} : Multiset ℕ), ({4, 7} : Multiset ℕ)], [({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)], 7, 3, 4, 3, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({5, 6} : Multiset ℕ), ({5, 6} : Multiset ℕ), ({3, 4} : Multiset ℕ), ({4, 7} : Multiset ℕ), ({3, 7} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)])
    ⟨[({5, 6} : Multiset ℕ), ({5, 6} : Multiset ℕ)], [({3, 7} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)], 7, 3, 4, 4, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({5, 6} : Multiset ℕ), ({3, 5} : Multiset ℕ), ({4, 6} : Multiset ℕ), ({4, 7} : Multiset ℕ), ({3, 7} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)])
    ⟨[({5, 6} : Multiset ℕ)], [({4, 7} : Multiset ℕ), ({3, 7} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)], 6, 3, 5, 4, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({3, 5} : Multiset ℕ), ({5, 6} : Multiset ℕ), ({4, 6} : Multiset ℕ), ({4, 7} : Multiset ℕ), ({3, 7} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)])
    ⟨[], [({4, 6} : Multiset ℕ), ({4, 7} : Multiset ℕ), ({3, 7} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)], 6, 3, 5, 5, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({3, 5} : Multiset ℕ), ({5, 6} : Multiset ℕ), ({4, 6} : Multiset ℕ), ({4, 7} : Multiset ℕ), ({2, 3} : Multiset ℕ), ({2, 7} : Multiset ℕ), ({1, 1} : Multiset ℕ)])
    ⟨[({3, 5} : Multiset ℕ), ({5, 6} : Multiset ℕ), ({4, 6} : Multiset ℕ), ({4, 7} : Multiset ℕ)], [({1, 1} : Multiset ℕ)], 7, 2, 3, 2, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({3, 5} : Multiset ℕ), ({5, 6} : Multiset ℕ), ({4, 6} : Multiset ℕ), ({2, 4} : Multiset ℕ), ({3, 7} : Multiset ℕ), ({2, 7} : Multiset ℕ), ({1, 1} : Multiset ℕ)])
    ⟨[({3, 5} : Multiset ℕ), ({5, 6} : Multiset ℕ), ({4, 6} : Multiset ℕ)], [({2, 7} : Multiset ℕ), ({1, 1} : Multiset ℕ)], 7, 2, 4, 3, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({3, 5} : Multiset ℕ), ({5, 6} : Multiset ℕ), ({2, 4} : Multiset ℕ), ({4, 6} : Multiset ℕ), ({3, 7} : Multiset ℕ), ({2, 7} : Multiset ℕ), ({1, 1} : Multiset ℕ)])
    ⟨[({3, 5} : Multiset ℕ), ({5, 6} : Multiset ℕ)], [({3, 7} : Multiset ℕ), ({2, 7} : Multiset ℕ), ({1, 1} : Multiset ℕ)], 6, 2, 4, 4, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({3, 5} : Multiset ℕ), ({2, 5} : Multiset ℕ), ({4, 6} : Multiset ℕ), ({4, 6} : Multiset ℕ), ({3, 7} : Multiset ℕ), ({2, 7} : Multiset ℕ), ({1, 1} : Multiset ℕ)])
    ⟨[({3, 5} : Multiset ℕ)], [({4, 6} : Multiset ℕ), ({3, 7} : Multiset ℕ), ({2, 7} : Multiset ℕ), ({1, 1} : Multiset ℕ)], 6, 2, 5, 4, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({3, 5} : Multiset ℕ), ({2, 5} : Multiset ℕ), ({4, 6} : Multiset ℕ), ({4, 6} : Multiset ℕ), ({3, 7} : Multiset ℕ), ({1, 2} : Multiset ℕ), ({1, 7} : Multiset ℕ)])
    ⟨[({3, 5} : Multiset ℕ), ({2, 5} : Multiset ℕ), ({4, 6} : Multiset ℕ), ({4, 6} : Multiset ℕ), ({3, 7} : Multiset ℕ)], [], 7, 1, 2, 1, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({3, 5} : Multiset ℕ), ({2, 5} : Multiset ℕ), ({4, 6} : Multiset ℕ), ({4, 6} : Multiset ℕ), ({1, 3} : Multiset ℕ), ({2, 7} : Multiset ℕ), ({1, 7} : Multiset ℕ)])
    ⟨[({3, 5} : Multiset ℕ), ({2, 5} : Multiset ℕ), ({4, 6} : Multiset ℕ), ({4, 6} : Multiset ℕ)], [({1, 7} : Multiset ℕ)], 7, 1, 3, 2, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({3, 5} : Multiset ℕ), ({2, 5} : Multiset ℕ), ({4, 6} : Multiset ℕ), ({1, 4} : Multiset ℕ), ({3, 6} : Multiset ℕ), ({2, 7} : Multiset ℕ), ({1, 7} : Multiset ℕ)])
    ⟨[({3, 5} : Multiset ℕ), ({2, 5} : Multiset ℕ), ({4, 6} : Multiset ℕ)], [({2, 7} : Multiset ℕ), ({1, 7} : Multiset ℕ)], 6, 1, 4, 3, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({3, 5} : Multiset ℕ), ({2, 5} : Multiset ℕ), ({1, 4} : Multiset ℕ), ({4, 6} : Multiset ℕ), ({3, 6} : Multiset ℕ), ({2, 7} : Multiset ℕ), ({1, 7} : Multiset ℕ)])
    ⟨[({3, 5} : Multiset ℕ), ({2, 5} : Multiset ℕ)], [({3, 6} : Multiset ℕ), ({2, 7} : Multiset ℕ), ({1, 7} : Multiset ℕ)], 6, 1, 4, 4, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({3, 5} : Multiset ℕ), ({1, 2} : Multiset ℕ), ({4, 5} : Multiset ℕ), ({4, 6} : Multiset ℕ), ({3, 6} : Multiset ℕ), ({2, 7} : Multiset ℕ), ({1, 7} : Multiset ℕ)])
    ⟨[({3, 5} : Multiset ℕ)], [({4, 6} : Multiset ℕ), ({3, 6} : Multiset ℕ), ({2, 7} : Multiset ℕ), ({1, 7} : Multiset ℕ)], 5, 1, 2, 4, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({1, 3} : Multiset ℕ), ({2, 5} : Multiset ℕ), ({4, 5} : Multiset ℕ), ({4, 6} : Multiset ℕ), ({3, 6} : Multiset ℕ), ({2, 7} : Multiset ℕ), ({1, 7} : Multiset ℕ)])
    ⟨[], [({4, 5} : Multiset ℕ), ({4, 6} : Multiset ℕ), ({3, 6} : Multiset ℕ), ({2, 7} : Multiset ℕ), ({1, 7} : Multiset ℕ)], 5, 1, 3, 2, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({1, 3} : Multiset ℕ), ({2, 5} : Multiset ℕ), ({4, 5} : Multiset ℕ), ({4, 6} : Multiset ℕ), ({3, 6} : Multiset ℕ), ({1, 2} : Multiset ℕ), ({7, 7} : Multiset ℕ)])
    ⟨[({1, 3} : Multiset ℕ), ({2, 5} : Multiset ℕ), ({4, 5} : Multiset ℕ), ({4, 6} : Multiset ℕ), ({3, 6} : Multiset ℕ)], [], 7, 1, 2, 7, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({1, 3} : Multiset ℕ), ({2, 5} : Multiset ℕ), ({4, 5} : Multiset ℕ), ({4, 6} : Multiset ℕ), ({1, 3} : Multiset ℕ), ({2, 6} : Multiset ℕ), ({7, 7} : Multiset ℕ)])
    ⟨[({1, 3} : Multiset ℕ), ({2, 5} : Multiset ℕ), ({4, 5} : Multiset ℕ), ({4, 6} : Multiset ℕ)], [({7, 7} : Multiset ℕ)], 6, 1, 3, 2, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({1, 3} : Multiset ℕ), ({2, 5} : Multiset ℕ), ({4, 5} : Multiset ℕ), ({1, 4} : Multiset ℕ), ({3, 6} : Multiset ℕ), ({2, 6} : Multiset ℕ), ({7, 7} : Multiset ℕ)])
    ⟨[({1, 3} : Multiset ℕ), ({2, 5} : Multiset ℕ), ({4, 5} : Multiset ℕ)], [({2, 6} : Multiset ℕ), ({7, 7} : Multiset ℕ)], 6, 1, 4, 3, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({1, 3} : Multiset ℕ), ({2, 5} : Multiset ℕ), ({1, 4} : Multiset ℕ), ({4, 5} : Multiset ℕ), ({3, 6} : Multiset ℕ), ({2, 6} : Multiset ℕ), ({7, 7} : Multiset ℕ)])
    ⟨[({1, 3} : Multiset ℕ), ({2, 5} : Multiset ℕ)], [({3, 6} : Multiset ℕ), ({2, 6} : Multiset ℕ), ({7, 7} : Multiset ℕ)], 5, 1, 4, 4, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({1, 3} : Multiset ℕ), ({1, 2} : Multiset ℕ), ({4, 5} : Multiset ℕ), ({4, 5} : Multiset ℕ), ({3, 6} : Multiset ℕ), ({2, 6} : Multiset ℕ), ({7, 7} : Multiset ℕ)])
    ⟨[({1, 3} : Multiset ℕ)], [({4, 5} : Multiset ℕ), ({3, 6} : Multiset ℕ), ({2, 6} : Multiset ℕ), ({7, 7} : Multiset ℕ)], 5, 1, 2, 4, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({1, 1} : Multiset ℕ), ({2, 3} : Multiset ℕ), ({4, 5} : Multiset ℕ), ({4, 5} : Multiset ℕ), ({3, 6} : Multiset ℕ), ({2, 6} : Multiset ℕ), ({7, 7} : Multiset ℕ)])
    ⟨[], [({4, 5} : Multiset ℕ), ({4, 5} : Multiset ℕ), ({3, 6} : Multiset ℕ), ({2, 6} : Multiset ℕ), ({7, 7} : Multiset ℕ)], 3, 1, 1, 2, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({1, 1} : Multiset ℕ), ({2, 3} : Multiset ℕ), ({4, 5} : Multiset ℕ), ({4, 5} : Multiset ℕ), ({2, 3} : Multiset ℕ), ({6, 6} : Multiset ℕ), ({7, 7} : Multiset ℕ)])
    ⟨[({1, 1} : Multiset ℕ), ({2, 3} : Multiset ℕ), ({4, 5} : Multiset ℕ), ({4, 5} : Multiset ℕ)], [({7, 7} : Multiset ℕ)], 6, 2, 3, 6, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({1, 1} : Multiset ℕ), ({2, 3} : Multiset ℕ), ({4, 5} : Multiset ℕ), ({2, 4} : Multiset ℕ), ({3, 5} : Multiset ℕ), ({6, 6} : Multiset ℕ), ({7, 7} : Multiset ℕ)])
    ⟨[({1, 1} : Multiset ℕ), ({2, 3} : Multiset ℕ), ({4, 5} : Multiset ℕ)], [({6, 6} : Multiset ℕ), ({7, 7} : Multiset ℕ)], 5, 2, 4, 3, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({1, 1} : Multiset ℕ), ({2, 3} : Multiset ℕ), ({2, 4} : Multiset ℕ), ({4, 5} : Multiset ℕ), ({3, 5} : Multiset ℕ), ({6, 6} : Multiset ℕ), ({7, 7} : Multiset ℕ)])
    ⟨[({1, 1} : Multiset ℕ), ({2, 3} : Multiset ℕ)], [({3, 5} : Multiset ℕ), ({6, 6} : Multiset ℕ), ({7, 7} : Multiset ℕ)], 5, 2, 4, 4, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({1, 1} : Multiset ℕ), ({2, 3} : Multiset ℕ), ({2, 4} : Multiset ℕ), ({3, 4} : Multiset ℕ), ({5, 5} : Multiset ℕ), ({6, 6} : Multiset ℕ), ({7, 7} : Multiset ℕ)])
    ⟨[({1, 1} : Multiset ℕ), ({2, 3} : Multiset ℕ), ({2, 4} : Multiset ℕ)], [({6, 6} : Multiset ℕ), ({7, 7} : Multiset ℕ)], 5, 3, 4, 5, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({1, 1} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({3, 4} : Multiset ℕ), ({3, 4} : Multiset ℕ), ({5, 5} : Multiset ℕ), ({6, 6} : Multiset ℕ), ({7, 7} : Multiset ℕ)])
    ⟨[({1, 1} : Multiset ℕ)], [({3, 4} : Multiset ℕ), ({5, 5} : Multiset ℕ), ({6, 6} : Multiset ℕ), ({7, 7} : Multiset ℕ)], 3, 2, 2, 4, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({1, 1} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({3, 3} : Multiset ℕ), ({4, 4} : Multiset ℕ), ({5, 5} : Multiset ℕ), ({6, 6} : Multiset ℕ), ({7, 7} : Multiset ℕ)])
    ⟨[({1, 1} : Multiset ℕ), ({2, 2} : Multiset ℕ)], [({5, 5} : Multiset ℕ), ({6, 6} : Multiset ℕ), ({7, 7} : Multiset ℕ)], 4, 3, 3, 4, by decide, by decide, by decide⟩ <|
  ReachIn.refl _

lemma reach8 : ReachIn 40 (start 8) (goal 8) := by
  rw [show start 8 = [({8, 8} : Multiset ℕ), ({7, 7} : Multiset ℕ), ({6, 6} : Multiset ℕ), ({5, 5} : Multiset ℕ), ({4, 4} : Multiset ℕ), ({3, 3} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)] by decide, show goal 8 = [({1, 1} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({3, 3} : Multiset ℕ), ({4, 4} : Multiset ℕ), ({5, 5} : Multiset ℕ), ({6, 6} : Multiset ℕ), ({7, 7} : Multiset ℕ), ({8, 8} : Multiset ℕ)] by decide]
  exact
  ReachIn.step (q := [({7, 8} : Multiset ℕ), ({7, 8} : Multiset ℕ), ({6, 6} : Multiset ℕ), ({5, 5} : Multiset ℕ), ({4, 4} : Multiset ℕ), ({3, 3} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)])
    ⟨[], [({6, 6} : Multiset ℕ), ({5, 5} : Multiset ℕ), ({4, 4} : Multiset ℕ), ({3, 3} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)], 8, 7, 8, 7, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({7, 8} : Multiset ℕ), ({6, 7} : Multiset ℕ), ({6, 8} : Multiset ℕ), ({5, 5} : Multiset ℕ), ({4, 4} : Multiset ℕ), ({3, 3} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)])
    ⟨[({7, 8} : Multiset ℕ)], [({5, 5} : Multiset ℕ), ({4, 4} : Multiset ℕ), ({3, 3} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)], 8, 6, 7, 6, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({6, 7} : Multiset ℕ), ({7, 8} : Multiset ℕ), ({6, 8} : Multiset ℕ), ({5, 5} : Multiset ℕ), ({4, 4} : Multiset ℕ), ({3, 3} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)])
    ⟨[], [({6, 8} : Multiset ℕ), ({5, 5} : Multiset ℕ), ({4, 4} : Multiset ℕ), ({3, 3} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)], 8, 6, 7, 7, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({6, 7} : Multiset ℕ), ({7, 8} : Multiset ℕ), ({5, 6} : Multiset ℕ), ({5, 8} : Multiset ℕ), ({4, 4} : Multiset ℕ), ({3, 3} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)])
    ⟨[({6, 7} : Multiset ℕ), ({7, 8} : Multiset ℕ)], [({4, 4} : Multiset ℕ), ({3, 3} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)], 8, 5, 6, 5, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({6, 7} : Multiset ℕ), ({5, 7} : Multiset ℕ), ({6, 8} : Multiset ℕ), ({5, 8} : Multiset ℕ), ({4, 4} : Multiset ℕ), ({3, 3} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)])
    ⟨[({6, 7} : Multiset ℕ)], [({5, 8} : Multiset ℕ), ({4, 4} : Multiset ℕ), ({3, 3} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)], 8, 5, 7, 6, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({6, 7} : Multiset ℕ), ({5, 7} : Multiset ℕ), ({6, 8} : Multiset ℕ), ({4, 5} : Multiset ℕ), ({4, 8} : Multiset ℕ), ({3, 3} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)])
    ⟨[({6, 7} : Multiset ℕ), ({5, 7} : Multiset ℕ), ({6, 8} : Multiset ℕ)], [({3, 3} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)], 8, 4, 5, 4, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({6, 7} : Multiset ℕ), ({5, 7} : Multiset ℕ), ({4, 6} : Multiset ℕ), ({5, 8} : Multiset ℕ), ({4, 8} : Multiset ℕ), ({3, 3} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)])
    ⟨[({6, 7} : Multiset ℕ), ({5, 7} : Multiset ℕ)], [({4, 8} : Multiset ℕ), ({3, 3} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)], 8, 4, 6, 5, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({6, 7} : Multiset ℕ), ({4, 5} : Multiset ℕ), ({6, 7} : Multiset ℕ), ({5, 8} : Multiset ℕ), ({4, 8} : Multiset ℕ), ({3, 3} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)])
    ⟨[({6, 7} : Multiset ℕ)], [({5, 8} : Multiset ℕ), ({4, 8} : Multiset ℕ), ({3, 3} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)], 7, 4, 5, 6, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({4, 6} : Multiset ℕ), ({5, 7} : Multiset ℕ), ({6, 7} : Multiset ℕ), ({5, 8} : Multiset ℕ), ({4, 8} : Multiset ℕ), ({3, 3} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)])
    ⟨[], [({6, 7} : Multiset ℕ), ({5, 8} : Multiset ℕ), ({4, 8} : Multiset ℕ), ({3, 3} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)], 7, 4, 6, 5, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({4, 6} : Multiset ℕ), ({5, 7} : Multiset ℕ), ({6, 7} : Multiset ℕ), ({5, 8} : Multiset ℕ), ({3, 4} : Multiset ℕ), ({3, 8} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)])
    ⟨[({4, 6} : Multiset ℕ), ({5, 7} : Multiset ℕ), ({6, 7} : Multiset ℕ), ({5, 8} : Multiset ℕ)], [({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)], 8, 3, 4, 3, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({4, 6} : Multiset ℕ), ({5, 7} : Multiset ℕ), ({6, 7} : Multiset ℕ), ({3, 5} : Multiset ℕ), ({4, 8} : Multiset ℕ), ({3, 8} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)])
    ⟨[({4, 6} : Multiset ℕ), ({5, 7} : Multiset ℕ), ({6, 7} : Multiset ℕ)], [({3, 8} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)], 8, 3, 5, 4, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({4, 6} : Multiset ℕ), ({5, 7} : Multiset ℕ), ({3, 6} : Multiset ℕ), ({5, 7} : Multiset ℕ), ({4, 8} : Multiset ℕ), ({3, 8} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)])
    ⟨[({4, 6} : Multiset ℕ), ({5, 7} : Multiset ℕ)], [({4, 8} : Multiset ℕ), ({3, 8} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({1, 1} : Multiset ℕ)], 7, 3, 6, 5, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({4, 6} : Multiset ℕ), ({5, 7} : Multiset ℕ), ({3, 6} : Multiset ℕ), ({5, 7} : Multiset ℕ), ({4, 8} : Multiset ℕ), ({2, 3} : Multiset ℕ), ({2, 8} : Multiset ℕ), ({1, 1} : Multiset ℕ)])
    ⟨[({4, 6} : Multiset ℕ), ({5, 7} : Multiset ℕ), ({3, 6} : Multiset ℕ), ({5, 7} : Multiset ℕ), ({4, 8} : Multiset ℕ)], [({1, 1} : Multiset ℕ)], 8, 2, 3, 2, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({4, 6} : Multiset ℕ), ({5, 7} : Multiset ℕ), ({3, 6} : Multiset ℕ), ({5, 7} : Multiset ℕ), ({2, 4} : Multiset ℕ), ({3, 8} : Multiset ℕ), ({2, 8} : Multiset ℕ), ({1, 1} : Multiset ℕ)])
    ⟨[({4, 6} : Multiset ℕ), ({5, 7} : Multiset ℕ), ({3, 6} : Multiset ℕ), ({5, 7} : Multiset ℕ)], [({2, 8} : Multiset ℕ), ({1, 1} : Multiset ℕ)], 8, 2, 4, 3, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({4, 6} : Multiset ℕ), ({5, 7} : Multiset ℕ), ({3, 6} : Multiset ℕ), ({2, 5} : Multiset ℕ), ({4, 7} : Multiset ℕ), ({3, 8} : Multiset ℕ), ({2, 8} : Multiset ℕ), ({1, 1} : Multiset ℕ)])
    ⟨[({4, 6} : Multiset ℕ), ({5, 7} : Multiset ℕ), ({3, 6} : Multiset ℕ)], [({3, 8} : Multiset ℕ), ({2, 8} : Multiset ℕ), ({1, 1} : Multiset ℕ)], 7, 2, 5, 4, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({4, 6} : Multiset ℕ), ({5, 7} : Multiset ℕ), ({3, 6} : Multiset ℕ), ({2, 5} : Multiset ℕ), ({4, 7} : Multiset ℕ), ({3, 8} : Multiset ℕ), ({1, 2} : Multiset ℕ), ({1, 8} : Multiset ℕ)])
    ⟨[({4, 6} : Multiset ℕ), ({5, 7} : Multiset ℕ), ({3, 6} : Multiset ℕ), ({2, 5} : Multiset ℕ), ({4, 7} : Multiset ℕ), ({3, 8} : Multiset ℕ)], [], 8, 1, 2, 1, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({4, 6} : Multiset ℕ), ({5, 7} : Multiset ℕ), ({3, 6} : Multiset ℕ), ({2, 5} : Multiset ℕ), ({4, 7} : Multiset ℕ), ({1, 3} : Multiset ℕ), ({2, 8} : Multiset ℕ), ({1, 8} : Multiset ℕ)])
    ⟨[({4, 6} : Multiset ℕ), ({5, 7} : Multiset ℕ), ({3, 6} : Multiset ℕ), ({2, 5} : Multiset ℕ), ({4, 7} : Multiset ℕ)], [({1, 8} : Multiset ℕ)], 8, 1, 3, 2, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({4, 6} : Multiset ℕ), ({5, 7} : Multiset ℕ), ({3, 6} : Multiset ℕ), ({2, 5} : Multiset ℕ), ({1, 4} : Multiset ℕ), ({3, 7} : Multiset ℕ), ({2, 8} : Multiset ℕ), ({1, 8} : Multiset ℕ)])
    ⟨[({4, 6} : Multiset ℕ), ({5, 7} : Multiset ℕ), ({3, 6} : Multiset ℕ), ({2, 5} : Multiset ℕ)], [({2, 8} : Multiset ℕ), ({1, 8} : Multiset ℕ)], 7, 1, 4, 3, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({4, 6} : Multiset ℕ), ({5, 7} : Multiset ℕ), ({3, 6} : Multiset ℕ), ({1, 2} : Multiset ℕ), ({4, 5} : Multiset ℕ), ({3, 7} : Multiset ℕ), ({2, 8} : Multiset ℕ), ({1, 8} : Multiset ℕ)])
    ⟨[({4, 6} : Multiset ℕ), ({5, 7} : Multiset ℕ), ({3, 6} : Multiset ℕ)], [({3, 7} : Multiset ℕ), ({2, 8} : Multiset ℕ), ({1, 8} : Multiset ℕ)], 5, 1, 2, 4, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({4, 6} : Multiset ℕ), ({5, 7} : Multiset ℕ), ({1, 3} : Multiset ℕ), ({2, 6} : Multiset ℕ), ({4, 5} : Multiset ℕ), ({3, 7} : Multiset ℕ), ({2, 8} : Multiset ℕ), ({1, 8} : Multiset ℕ)])
    ⟨[({4, 6} : Multiset ℕ), ({5, 7} : Multiset ℕ)], [({4, 5} : Multiset ℕ), ({3, 7} : Multiset ℕ), ({2, 8} : Multiset ℕ), ({1, 8} : Multiset ℕ)], 6, 1, 3, 2, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({4, 6} : Multiset ℕ), ({1, 5} : Multiset ℕ), ({3, 7} : Multiset ℕ), ({2, 6} : Multiset ℕ), ({4, 5} : Multiset ℕ), ({3, 7} : Multiset ℕ), ({2, 8} : Multiset ℕ), ({1, 8} : Multiset ℕ)])
    ⟨[({4, 6} : Multiset ℕ)], [({2, 6} : Multiset ℕ), ({4, 5} : Multiset ℕ), ({3, 7} : Multiset ℕ), ({2, 8} : Multiset ℕ), ({1, 8} : Multiset ℕ)], 7, 1, 5, 3, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({1, 4} : Multiset ℕ), ({5, 6} : Multiset ℕ), ({3, 7} : Multiset ℕ), ({2, 6} : Multiset ℕ), ({4, 5} : Multiset ℕ), ({3, 7} : Multiset ℕ), ({2, 8} : Multiset ℕ), ({1, 8} : Multiset ℕ)])
    ⟨[], [({3, 7} : Multiset ℕ), ({2, 6} : Multiset ℕ), ({4, 5} : Multiset ℕ), ({3, 7} : Multiset ℕ), ({2, 8} : Multiset ℕ), ({1, 8} : Multiset ℕ)], 6, 1, 4, 5, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({1, 4} : Multiset ℕ), ({5, 6} : Multiset ℕ), ({2, 3} : Multiset ℕ), ({6, 7} : Multiset ℕ), ({4, 5} : Multiset ℕ), ({3, 7} : Multiset ℕ), ({2, 8} : Multiset ℕ), ({1, 8} : Multiset ℕ)])
    ⟨[({1, 4} : Multiset ℕ), ({5, 6} : Multiset ℕ)], [({4, 5} : Multiset ℕ), ({3, 7} : Multiset ℕ), ({2, 8} : Multiset ℕ), ({1, 8} : Multiset ℕ)], 7, 2, 3, 6, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({1, 4} : Multiset ℕ), ({2, 5} : Multiset ℕ), ({3, 6} : Multiset ℕ), ({6, 7} : Multiset ℕ), ({4, 5} : Multiset ℕ), ({3, 7} : Multiset ℕ), ({2, 8} : Multiset ℕ), ({1, 8} : Multiset ℕ)])
    ⟨[({1, 4} : Multiset ℕ)], [({6, 7} : Multiset ℕ), ({4, 5} : Multiset ℕ), ({3, 7} : Multiset ℕ), ({2, 8} : Multiset ℕ), ({1, 8} : Multiset ℕ)], 6, 2, 5, 3, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({1, 4} : Multiset ℕ), ({2, 5} : Multiset ℕ), ({3, 6} : Multiset ℕ), ({4, 6} : Multiset ℕ), ({5, 7} : Multiset ℕ), ({3, 7} : Multiset ℕ), ({2, 8} : Multiset ℕ), ({1, 8} : Multiset ℕ)])
    ⟨[({1, 4} : Multiset ℕ), ({2, 5} : Multiset ℕ), ({3, 6} : Multiset ℕ)], [({3, 7} : Multiset ℕ), ({2, 8} : Multiset ℕ), ({1, 8} : Multiset ℕ)], 7, 4, 6, 5, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({1, 4} : Multiset ℕ), ({2, 5} : Multiset ℕ), ({3, 6} : Multiset ℕ), ({4, 6} : Multiset ℕ), ({5, 7} : Multiset ℕ), ({3, 7} : Multiset ℕ), ({1, 2} : Multiset ℕ), ({8, 8} : Multiset ℕ)])
    ⟨[({1, 4} : Multiset ℕ), ({2, 5} : Multiset ℕ), ({3, 6} : Multiset ℕ), ({4, 6} : Multiset ℕ), ({5, 7} : Multiset ℕ), ({3, 7} : Multiset ℕ)], [], 8, 1, 2, 8, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({1, 4} : Multiset ℕ), ({2, 5} : Multiset ℕ), ({3, 6} : Multiset ℕ), ({4, 6} : Multiset ℕ), ({5, 7} : Multiset ℕ), ({1, 3} : Multiset ℕ), ({2, 7} : Multiset ℕ), ({8, 8} : Multiset ℕ)])
    ⟨[({1, 4} : Multiset ℕ), ({2, 5} : Multiset ℕ), ({3, 6} : Multiset ℕ), ({4, 6} : Multiset ℕ), ({5, 7} : Multiset ℕ)], [({8, 8} : Multiset ℕ)], 7, 1, 3, 2, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({1, 4} : Multiset ℕ), ({2, 5} : Multiset ℕ), ({3, 6} : Multiset ℕ), ({4, 6} : Multiset ℕ), ({1, 5} : Multiset ℕ), ({3, 7} : Multiset ℕ), ({2, 7} : Multiset ℕ), ({8, 8} : Multiset ℕ)])
    ⟨[({1, 4} : Multiset ℕ), ({2, 5} : Multiset ℕ), ({3, 6} : Multiset ℕ), ({4, 6} : Multiset ℕ)], [({2, 7} : Multiset ℕ), ({8, 8} : Multiset ℕ)], 7, 1, 5, 3, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({1, 4} : Multiset ℕ), ({2, 5} : Multiset ℕ), ({3, 6} : Multiset ℕ), ({1, 4} : Multiset ℕ), ({5, 6} : Multiset ℕ), ({3, 7} : Multiset ℕ), ({2, 7} : Multiset ℕ), ({8, 8} : Multiset ℕ)])
    ⟨[({1, 4} : Multiset ℕ), ({2, 5} : Multiset ℕ), ({3, 6} : Multiset ℕ)], [({3, 7} : Multiset ℕ), ({2, 7} : Multiset ℕ), ({8, 8} : Multiset ℕ)], 6, 1, 4, 5, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({1, 4} : Multiset ℕ), ({2, 5} : Multiset ℕ), ({1, 3} : Multiset ℕ), ({4, 6} : Multiset ℕ), ({5, 6} : Multiset ℕ), ({3, 7} : Multiset ℕ), ({2, 7} : Multiset ℕ), ({8, 8} : Multiset ℕ)])
    ⟨[({1, 4} : Multiset ℕ), ({2, 5} : Multiset ℕ)], [({5, 6} : Multiset ℕ), ({3, 7} : Multiset ℕ), ({2, 7} : Multiset ℕ), ({8, 8} : Multiset ℕ)], 6, 1, 3, 4, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({1, 4} : Multiset ℕ), ({1, 2} : Multiset ℕ), ({3, 5} : Multiset ℕ), ({4, 6} : Multiset ℕ), ({5, 6} : Multiset ℕ), ({3, 7} : Multiset ℕ), ({2, 7} : Multiset ℕ), ({8, 8} : Multiset ℕ)])
    ⟨[({1, 4} : Multiset ℕ)], [({4, 6} : Multiset ℕ), ({5, 6} : Multiset ℕ), ({3, 7} : Multiset ℕ), ({2, 7} : Multiset ℕ), ({8, 8} : Multiset ℕ)], 5, 1, 2, 3, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({1, 1} : Multiset ℕ), ({2, 4} : Multiset ℕ), ({3, 5} : Multiset ℕ), ({4, 6} : Multiset ℕ), ({5, 6} : Multiset ℕ), ({3, 7} : Multiset ℕ), ({2, 7} : Multiset ℕ), ({8, 8} : Multiset ℕ)])
    ⟨[], [({3, 5} : Multiset ℕ), ({4, 6} : Multiset ℕ), ({5, 6} : Multiset ℕ), ({3, 7} : Multiset ℕ), ({2, 7} : Multiset ℕ), ({8, 8} : Multiset ℕ)], 4, 1, 1, 2, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({1, 1} : Multiset ℕ), ({2, 4} : Multiset ℕ), ({3, 5} : Multiset ℕ), ({4, 6} : Multiset ℕ), ({5, 6} : Multiset ℕ), ({2, 3} : Multiset ℕ), ({7, 7} : Multiset ℕ), ({8, 8} : Multiset ℕ)])
    ⟨[({1, 1} : Multiset ℕ), ({2, 4} : Multiset ℕ), ({3, 5} : Multiset ℕ), ({4, 6} : Multiset ℕ), ({5, 6} : Multiset ℕ)], [({8, 8} : Multiset ℕ)], 7, 2, 3, 7, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({1, 1} : Multiset ℕ), ({2, 4} : Multiset ℕ), ({3, 5} : Multiset ℕ), ({4, 6} : Multiset ℕ), ({2, 5} : Multiset ℕ), ({3, 6} : Multiset ℕ), ({7, 7} : Multiset ℕ), ({8, 8} : Multiset ℕ)])
    ⟨[({1, 1} : Multiset ℕ), ({2, 4} : Multiset ℕ), ({3, 5} : Multiset ℕ), ({4, 6} : Multiset ℕ)], [({7, 7} : Multiset ℕ), ({8, 8} : Multiset ℕ)], 6, 2, 5, 3, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({1, 1} : Multiset ℕ), ({2, 4} : Multiset ℕ), ({3, 5} : Multiset ℕ), ({2, 4} : Multiset ℕ), ({5, 6} : Multiset ℕ), ({3, 6} : Multiset ℕ), ({7, 7} : Multiset ℕ), ({8, 8} : Multiset ℕ)])
    ⟨[({1, 1} : Multiset ℕ), ({2, 4} : Multiset ℕ), ({3, 5} : Multiset ℕ)], [({3, 6} : Multiset ℕ), ({7, 7} : Multiset ℕ), ({8, 8} : Multiset ℕ)], 6, 2, 4, 5, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({1, 1} : Multiset ℕ), ({2, 4} : Multiset ℕ), ({2, 3} : Multiset ℕ), ({4, 5} : Multiset ℕ), ({5, 6} : Multiset ℕ), ({3, 6} : Multiset ℕ), ({7, 7} : Multiset ℕ), ({8, 8} : Multiset ℕ)])
    ⟨[({1, 1} : Multiset ℕ), ({2, 4} : Multiset ℕ)], [({5, 6} : Multiset ℕ), ({3, 6} : Multiset ℕ), ({7, 7} : Multiset ℕ), ({8, 8} : Multiset ℕ)], 5, 2, 3, 4, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({1, 1} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({3, 4} : Multiset ℕ), ({4, 5} : Multiset ℕ), ({5, 6} : Multiset ℕ), ({3, 6} : Multiset ℕ), ({7, 7} : Multiset ℕ), ({8, 8} : Multiset ℕ)])
    ⟨[({1, 1} : Multiset ℕ)], [({4, 5} : Multiset ℕ), ({5, 6} : Multiset ℕ), ({3, 6} : Multiset ℕ), ({7, 7} : Multiset ℕ), ({8, 8} : Multiset ℕ)], 4, 2, 2, 3, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({1, 1} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({3, 4} : Multiset ℕ), ({4, 5} : Multiset ℕ), ({3, 5} : Multiset ℕ), ({6, 6} : Multiset ℕ), ({7, 7} : Multiset ℕ), ({8, 8} : Multiset ℕ)])
    ⟨[({1, 1} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({3, 4} : Multiset ℕ), ({4, 5} : Multiset ℕ)], [({7, 7} : Multiset ℕ), ({8, 8} : Multiset ℕ)], 6, 3, 5, 6, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({1, 1} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({3, 4} : Multiset ℕ), ({3, 4} : Multiset ℕ), ({5, 5} : Multiset ℕ), ({6, 6} : Multiset ℕ), ({7, 7} : Multiset ℕ), ({8, 8} : Multiset ℕ)])
    ⟨[({1, 1} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({3, 4} : Multiset ℕ)], [({6, 6} : Multiset ℕ), ({7, 7} : Multiset ℕ), ({8, 8} : Multiset ℕ)], 5, 3, 4, 5, by decide, by decide, by decide⟩ <|
  ReachIn.step (q := [({1, 1} : Multiset ℕ), ({2, 2} : Multiset ℕ), ({3, 3} : Multiset ℕ), ({4, 4} : Multiset ℕ), ({5, 5} : Multiset ℕ), ({6, 6} : Multiset ℕ), ({7, 7} : Multiset ℕ), ({8, 8} : Multiset ℕ)])
    ⟨[({1, 1} : Multiset ℕ), ({2, 2} : Multiset ℕ)], [({5, 5} : Multiset ℕ), ({6, 6} : Multiset ℕ), ({7, 7} : Multiset ℕ), ({8, 8} : Multiset ℕ)], 4, 3, 3, 4, by decide, by decide, by decide⟩ <|
  ReachIn.refl _

lemma a_eq_of (n k : ℕ) (hn : 2 ≤ n) (hk : 3 * k < n * (2 * n - 1) + 3)
    (h : ReachIn k (start n) (goal n)) : a n = k := by
  have hne : {k | ReachIn k (start n) (goal n)}.Nonempty := ⟨k, h⟩
  have hmem := Nat.sInf_mem hne
  have hle : a n ≤ k := Nat.sInf_le h
  have hlb := lower_bound n (a n) hn hmem
  omega

end Strehler2026

open Strehler2026 in
theorem solution : a 2 = 2 ∧ a 3 = 5 ∧ a 4 = 10 ∧ a 5 = 15 ∧ a 7 = 31 ∧ a 8 = 40 := by
  refine ⟨a_eq_of 2 2 (by norm_num) (by norm_num) ?_, a_eq_of 3 5 (by norm_num) (by norm_num) ?_,
    a_eq_of 4 10 (by norm_num) (by norm_num) ?_, a_eq_of 5 15 (by norm_num) (by norm_num) ?_,
    a_eq_of 7 31 (by norm_num) (by norm_num) ?_, a_eq_of 8 40 (by norm_num) (by norm_num) ?_⟩
  · exact reach2
  · exact reach3
  · exact reach4
  · exact reach5
  · exact reach7
  · exact reach8
