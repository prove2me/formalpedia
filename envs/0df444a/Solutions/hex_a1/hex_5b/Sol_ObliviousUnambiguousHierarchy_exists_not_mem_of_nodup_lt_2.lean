-- Prove2me | solution 2 for ObliviousUnambiguousHierarchy.exists_not_mem_of_nodup_lt
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T17:42:55.091632+00:00
-- url     : https://prove2.me/submissions/cb415007-ff19-4a2b-ba1b-7b35887a8b98

import Definitions.hex_1e.hex_9d.Def_ObliviousUnambiguousHierarchy_8TES2E

open ObliviousUnambiguousHierarchy

theorem solution {α : Type} [DecidableEq α] :
    ∀ (U Q : List α), U.Nodup → Q.length < U.length → ∃ s ∈ U, s ∉ Q := by
  intro U
  induction U with
  | nil => intro Q _ hlt; simp at hlt
  | cons a tl ih =>
      intro Q hnd hlt
      by_cases ha : a ∈ Q
      · -- Remove one occurrence of `a` from `Q` using `Q.erase a` (length drops by 1)
        have hnd_tl : tl.Nodup := (List.nodup_cons.mp hnd).2
        have hnot_in_tl : a ∉ tl := (List.nodup_cons.mp hnd).1
        have herase_len : (Q.erase a).length = Q.length - 1 := List.length_erase_of_mem ha
        have hlt_tl : (Q.erase a).length < tl.length := by
          simp only [List.length_cons] at hlt
          have hpos : 0 < Q.length := List.length_pos_of_mem ha
          omega
        rcases ih (Q.erase a) hnd_tl hlt_tl with ⟨s, hstl, hsnot⟩
        refine ⟨s, List.mem_cons_of_mem a hstl, ?_⟩
        intro hsQ
        have hsne : s ≠ a := fun heq => hnot_in_tl (heq ▸ hstl)
        exact hsnot ((List.mem_erase_of_ne hsne).mpr hsQ)
      · exact ⟨a, List.mem_cons_self, ha⟩
