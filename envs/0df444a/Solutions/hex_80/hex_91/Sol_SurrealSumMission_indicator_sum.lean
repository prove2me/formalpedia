-- Prove2me | solution 1 for SurrealSumMission_indicator_sum
-- status  : ACCEPTED   (prove)
-- author  : @opfromthestart
-- created : 2026-12-01T20:33:59.822971+00:00
-- url     : https://prove2.me/submissions/3a8b9658-f189-4e1b-8ebd-ed65d120f0fb

import Mathlib
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Definitions.hex_6f.hex_d6.Def_SurrealSumMission_SurrealLike
import Definitions.hex_93.hex_dd.Def_SurrealSumMission_Cut
import Definitions.hex_ec.hex_92.Def_SurrealSumMission_SumOp

open scoped BigOperators

variable (F : Type*) [SurrealSumMission_SurrealLike F]

theorem solution (S : SurrealSumMission_SumOp F) (c : F) (N : ℕ) :
    S.S (fun n => if n < N then c else 0) = (N : F) * c := by
  have hzero : S.S (fun _ : ℕ => (0 : F)) = 0 := by
    let z : ℕ → F := fun _ => 0
    have h := S.add z z
    have h' := congrArg (fun x : F => x - S.S z) h
    simpa [z] using h'.symm
  induction N with
  | zero =>
      simp only [Nat.not_lt_zero, if_false, hzero]
      simp
  | succ N ih =>
      have h := S.add (fun n => if n < N then c else 0)
        (fun n => if n = N then c else 0)
      have hfun : (fun n => if n < N + 1 then c else 0) =
          (fun n => (if n < N then c else 0) + (if n = N then c else 0)) := by
        funext n
        by_cases hN : n = N
        · subst n
          simp [Nat.lt_succ_self]
        · by_cases hn : n < N
          · have hn' : n < N + 1 := Nat.lt_trans hn (Nat.lt_succ_self N)
            simp [hn, hn', hN]
          · have hlt : N < n := Nat.lt_of_le_of_ne (Nat.le_of_not_gt hn) (Ne.symm hN)
            have hn' : ¬ n < N + 1 := Nat.not_lt.mpr (Nat.succ_le_iff.mpr hlt)
            simp [hn, hn', hN]
      rw [hfun, S.add, ih]
      have hs := S.scale c (fun n => if n = N then (1 : F) else 0)
      have hsing := S.singleton N
      -- hs : S (fun n => c * ite (n=N) 1 0) = c * S (ite...)
      have hfun2 : (fun n => if n = N then c else 0) =
          (fun n => c * (if n = N then (1 : F) else 0)) := by
        funext n; by_cases h : n = N <;> simp [h]
      rw [hfun2, hs, hsing]
      rw [Nat.cast_succ]
      ring

