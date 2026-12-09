-- Prove2me | solution 1 for Airr_9TJVTH.eq_add_of_le_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:19:28.191615+00:00
-- url     : https://prove2.me/submissions/9ee18d3f-546c-4075-bef0-0967d4dba57b

import Definitions.hex_62.hex_e6.Def_Core_9TJVTH

open Airr_9TJVTH

theorem solution {a b : Nat} (h : a ≤ b) : ∃ d : Nat, b = a + d := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | step _ ih =>
    rcases ih with ⟨d, hd⟩
    exact ⟨d + 1, congrArg Nat.succ hd⟩
