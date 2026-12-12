-- Prove2me | solution 1 for HarmonicFrameUncertainty.sorted_split_pivot
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T02:44:53.829696+00:00
-- url     : https://prove2.me/submissions/2ccdbb32-517a-4c52-a50a-e3a8fe75dde6

import Definitions.hex_15.hex_d4.Def_HarmonicFrameUncertaintyCore_95V8TT
import Theorems.hex_f6.hex_1e.Thm_HarmonicFrameUncertainty_sorted_head_ge_all

open HarmonicFrameUncertainty

theorem solution :
    ∀ (xs ys : List Nat),
      IsSortedDesc (xs ++ ys) → xs ≠ [] →
      ∃ m : Nat, (∀ x ∈ xs, m ≤ x) ∧ (∀ y ∈ ys, y ≤ m)
  | [], _, _, hne => absurd rfl hne
  | [a], ys, hsort, _ => by
    refine ⟨a, ?_, ?_⟩
    · intro x hx
      cases hx with
      | head => exact Nat.le_refl a
      | tail _ h' => nomatch h'
    · intro y hy
      exact sorted_head_ge_all hsort y hy
  | a :: b :: tl, ys, ⟨hba, htl⟩, _ => by
    obtain ⟨m, hge, hle⟩ := solution (b :: tl) ys htl (List.cons_ne_nil b tl)
    refine ⟨m, ?_, hle⟩
    intro x hx
    cases hx with
    | head => exact Nat.le_trans (hge b (List.Mem.head tl)) hba
    | tail _ hmem => exact hge x hmem
