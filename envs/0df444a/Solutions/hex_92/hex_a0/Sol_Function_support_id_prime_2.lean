-- Prove2me | solution 2 for Function.support_id_prime
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:20:48.50647+00:00
-- url     : https://prove2.me/submissions/ce68a802-feba-4a26-a640-f0455cbfb1f2

import Mathlib.Algebra.Notation.Support

open Function

variable {α : Type*} [Zero α]
theorem solution {α : Type*} [Zero α] : support (fun x : α ↦ x) = {0}ᶜ := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
