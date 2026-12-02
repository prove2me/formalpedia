-- Prove2me | solution 1 for SurrealSumMission_not_shift_invariant
-- status  : ACCEPTED   (prove)
-- author  : @opfromthestart
-- created : 2026-12-01T20:34:00.627261+00:00
-- url     : https://prove2.me/submissions/a723b02e-2d32-42ec-bd34-8ac26c15471b

import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_6f.hex_d6.Def_SurrealSumMission_SurrealLike
import Definitions.hex_93.hex_dd.Def_SurrealSumMission_Cut
import Definitions.hex_ec.hex_92.Def_SurrealSumMission_SumOp

open scoped BigOperators

variable (F : Type*) [SurrealSumMission_SurrealLike F]

theorem solution (S : SurrealSumMission_SumOp F) :
    ¬ ∀ f : ℕ → F, S.S (fun n => f (n + 1)) = S.S f := by
  intro h
  let f : ℕ → F := fun n => if n = 0 then 1 else 0
  have h0 := h f
  have hs := S.singleton 0
  -- left side is S of zero sequence
  have hl : S.S (fun n => f (n + 1)) = 0 := by
    have hzero : S.S (fun _ : ℕ => (0 : F)) = 0 := by
      let z : ℕ → F := fun _ => 0
      have h := S.add z z
      have h' := congrArg (fun x : F => x - S.S z) h
      simpa [z] using h'.symm
    calc
      S.S (fun n => f (n + 1)) = S.S (fun _ : ℕ => (0 : F)) :=
        S.congr (fun n => f (n + 1)) (fun _ => 0) (by intro n; simp [f])
      _ = 0 := hzero
  rw [hl, hs] at h0
  exact zero_ne_one h0

