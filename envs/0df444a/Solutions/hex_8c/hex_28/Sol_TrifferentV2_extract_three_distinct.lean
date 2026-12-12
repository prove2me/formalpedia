-- Prove2me | solution 1 for TrifferentV2.extract_three_distinct
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T18:30:29.201927+00:00
-- url     : https://prove2.me/submissions/242fbf5a-731a-4386-bfd8-013e0a584604

import Definitions.hex_75.hex_a9.Def_TrifferentV2_9S3TDX

open TrifferentV2 TrifferentV2.F9

theorem solution {α : Type} :
    ∀ (l : List α), l.Nodup → l.length ≥ 3 →
      ∃ x y z, x ∈ l ∧ y ∈ l ∧ z ∈ l ∧ x ≠ y ∧ y ≠ z ∧ x ≠ z
  | x :: y :: z :: rest, hnd, _ => by
    rw [List.nodup_cons] at hnd
    rcases hnd with ⟨hx, hnd1⟩
    rw [List.nodup_cons] at hnd1
    rcases hnd1 with ⟨hy, _⟩
    refine ⟨x, y, z, by simp, by simp, by simp, ?_, ?_, ?_⟩
    · intro h; subst h; exact hx (by simp)
    · intro h; subst h; exact hy (by simp)
    · intro h; subst h; exact hx (by simp)
  | [], _, h => by simp at h
  | [_], _, h => by simp at h
  | [_, _], _, h => by simp at h
