-- Prove2me | solution 1 for Z2LgtPetzWilsonV2.walk_hits_column
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:24:11.406071+00:00
-- url     : https://prove2.me/submissions/36b190b9-b168-402b-b7aa-54ea1c708c8c

import Definitions.hex_32.hex_8b.Def_Z2LgtPetzWilsonV2_9GV8T9
import Theorems.hex_e1.hex_97.Thm_Z2LgtPetzWilsonV2_ladderAdj_dx_le_one

open Z2LgtPetzWilsonV2

theorem solution (Lx k : Nat) :
    ∀ (path : List (Nat × Nat)), LadderWalk Lx path →
      ∀ (a c : Nat × Nat), path.head? = some a → path.getLast? = some c →
        a.1 ≤ k → k ≤ c.1 → ∃ v ∈ path, v.1 = k := by
  intro path hw
  induction hw with
  | single p _ _ =>
    intro a c ha hc hle hge
    simp at ha hc
    subst ha; subst hc
    exact ⟨p, List.mem_cons_self .., by omega⟩
  | cons p q rest hadj hw ih =>
    intro a c ha hc hle hge
    simp at ha
    subst ha
    have hdx := ladderAdj_dx_le_one Lx p q hadj
    by_cases hpk : p.1 = k
    · exact ⟨p, List.mem_cons_self .., hpk⟩
    · have hqle : q.1 ≤ k := by omega
      have hlast : (q :: rest).getLast? = some c := by
        simpa using hc
      obtain ⟨v, hv, hvk⟩ := ih q c rfl hlast hqle hge
      exact ⟨v, List.mem_cons_of_mem p hv, hvk⟩
