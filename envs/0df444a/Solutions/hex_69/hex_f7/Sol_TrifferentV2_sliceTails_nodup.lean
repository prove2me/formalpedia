-- Prove2me | solution 1 for TrifferentV2.sliceTails_nodup
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:31:52.559933+00:00
-- url     : https://prove2.me/submissions/57548d72-bb52-491e-85db-ee8a49fdeb43

import Definitions.hex_75.hex_a9.Def_TrifferentV2_9S3TDX
import Theorems.hex_46.hex_fd.Thm_TrifferentV2_mem_sliceTails_iff

open TrifferentV2 TrifferentV2.F9

theorem solution (a : Sym) (C : List Word) (hnd : C.Nodup) :
    (sliceTails a C).Nodup := by
  induction C with
  | nil => simp [sliceTails]
  | cons u us ih =>
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hu, hus⟩
    have ih' := ih hus
    simp only [sliceTails, List.filterMap_cons]
    cases u with
    | nil => exact ih'
    | cons c ws =>
      by_cases hca : c = a
      · subst hca
        simp only [beq_self_eq_true, ↓reduceIte, List.nodup_cons]
        refine ⟨?_, ih'⟩
        intro hmem
        exact hu ((mem_sliceTails_iff c us ws).mp hmem)
      · have hbeq : (c == a) = false := beq_false_of_ne hca
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        exact ih'
