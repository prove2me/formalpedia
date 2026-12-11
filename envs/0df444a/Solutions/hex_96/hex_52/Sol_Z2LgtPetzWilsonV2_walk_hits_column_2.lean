-- Prove2me | solution 2 for Z2LgtPetzWilsonV2.walk_hits_column
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T14:25:44.996419+00:00
-- url     : https://prove2.me/submissions/2837b3d9-a367-4d9b-8e63-4965411798c3

import Mathlib
import Definitions.hex_32.hex_8b.Def_Z2LgtPetzWilsonV2_9GV8T9

open Z2LgtPetzWilsonV2

theorem solution (Lx k : Nat) :
    ∀ (path : List (Nat × Nat)), LadderWalk Lx path →
      ∀ (a c : Nat × Nat), path.head? = some a → path.getLast? = some c →
        a.1 ≤ k → k ≤ c.1 → ∃ v ∈ path, v.1 = k := by
  intro path hw
  induction hw with
  | single p hx hy =>
    intro a c ha hc h1 h2
    simp at ha hc
    subst ha; subst hc
    exact ⟨p, by simp, le_antisymm h1 h2⟩
  | cons p q rest hadj hw ih =>
    intro a c ha hc h1 h2
    simp at ha
    subst ha
    have hc' : (q :: rest).getLast? = some c := by
      rw [List.getLast?_cons_cons] at hc; simpa using hc
    by_cases hq : k ≤ q.1
    · by_cases hp : p.1 = k
      · exact ⟨p, by simp, hp⟩
      · have hlt : p.1 < k := lt_of_le_of_ne h1 hp
        have : q.1 = k := by
          obtain ⟨_, _, _, _, h | h⟩ := hadj
          · omega
          · omega
        exact ⟨q, by simp, this⟩
    · obtain ⟨v, hv, hvk⟩ := ih q c (by simp) hc' (by omega) h2
      exact ⟨v, by simp [hv], hvk⟩
