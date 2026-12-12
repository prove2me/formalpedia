-- Prove2me | solution 2 for ShiftedSemigroupCore.hypercube_shell_type_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T08:06:18.667482+00:00
-- url     : https://prove2.me/submissions/6e10e0b1-4470-4373-917b-25b81ba71054

import Mathlib
import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2
open ShiftedSemigroupCore
theorem solution (m d : Nat) (hd : 2 ≤ d) :
    let c := geomSpan d m
    ((d - 2) * c + 1 - (d - 1) ^ m) + c = d ^ m - (d - 1) ^ m := by
  intro c
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d-2, by omega⟩
  have key : ∀ n, (e+1) * geomSpan (e+2) n + 1 = (e+2)^n ∧ (e+1)^n ≤ e * geomSpan (e+2) n + 1 := by
    intro n
    induction n with
    | zero => simp [geomSpan]
    | succ n ih =>
      obtain ⟨h1, h2⟩ := ih
      have h3 : (e+1)^n ≤ (e+2)^n := Nat.pow_le_pow_left (by omega) n
      simp only [geomSpan, pow_succ] at *
      constructor <;> nlinarith
  obtain ⟨h1, h2⟩ := key m
  have e1 : e + 2 - 2 = e := by omega
  have e2 : e + 2 - 1 = e + 1 := by omega
  simp only [c, e1]
  have e2' : e + 2 - 1 = e + 1 := e2
  rw [e2']
  have h5 : (e+1) * geomSpan (e+2) m = e * geomSpan (e+2) m + geomSpan (e+2) m := by rw [Nat.add_mul, Nat.one_mul]
  have h4 : (e+1)^m ≤ (e+2)^m := Nat.pow_le_pow_left (by omega) m
  omega
