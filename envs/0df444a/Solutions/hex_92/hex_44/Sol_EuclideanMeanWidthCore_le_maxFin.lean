-- Prove2me | solution 1 for EuclideanMeanWidthCore.le_maxFin
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T07:58:01.70347+00:00
-- url     : https://prove2.me/submissions/faec0ec1-dc36-4e07-937c-c4f687d9efb3

import Definitions.hex_16.hex_76.Def_EuclideanMeanWidthCore_9VAR7T

open EuclideanMeanWidthCore

theorem solution (n : Nat) (f : Fin (n + 1) → Int) (i : Fin (n + 1)) :
    f i ≤ maxFin n f := by
  induction n with
  | zero =>
    have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
    subst hi; exact Int.le_refl _
  | succ m ih =>
    simp only [maxFin]
    by_cases h : i.val = m + 1
    · have hi : i = ⟨m + 1, Nat.lt_succ_self (m + 1)⟩ := Fin.ext h
      subst hi; omega
    · have hlt : i.val < m + 1 := by omega
      have h1 := ih (fun j => f ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ⟨i.val, hlt⟩
      have heq : (⟨i.val, Nat.lt_succ_of_lt hlt⟩ : Fin (m + 2)) = i := Fin.ext rfl
      rw [heq] at h1
      omega
