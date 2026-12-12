-- Prove2me | solution 1 for TrifferentV2.mem_allWords_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:29:38.754387+00:00
-- url     : https://prove2.me/submissions/775ded91-1c62-4943-bc66-c40eac7107cd

import Definitions.hex_75.hex_a9.Def_TrifferentV2_9S3TDX
import Theorems.hex_db.hex_03.Thm_TrifferentV2_fin3_elim

open TrifferentV2 TrifferentV2.F9

theorem solution (n : Nat) (w : Word) :
    w ∈ allWords n ↔ w.length = n := by
  induction n generalizing w with
  | zero =>
    simp only [allWords, List.mem_singleton, List.length_eq_zero_iff]
  | succ n ih =>
    cases w with
    | nil =>
      simp [allWords]
    | cons a ws =>
      simp only [allWords, List.mem_append, List.mem_map, List.length_cons,
                 Nat.succ.injEq, List.cons.injEq]
      constructor
      · rintro ((⟨u, hu, _, rfl⟩ | ⟨u, hu, _, rfl⟩) | ⟨u, hu, _, rfl⟩) <;>
        exact (ih u).mp hu
      · intro hlen
        have hu : ws ∈ allWords n := (ih ws).mpr hlen
        revert a
        apply fin3_elim
        · left; left; exact ⟨ws, hu, rfl, rfl⟩
        · left; right; exact ⟨ws, hu, rfl, rfl⟩
        · right; exact ⟨ws, hu, rfl, rfl⟩
