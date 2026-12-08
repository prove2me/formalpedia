-- Prove2me | solution 3 for BookProof.SmCar.smul_apply_fock
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:43:47.683561+00:00
-- url     : https://prove2.me/submissions/ee34e7dd-3adb-4bf0-8624-2fca6ccbf92d

-- Generated from ChapterSmCarAlgebra.lean — theorem BookProof.SmCar.smul_apply_fock
import Mathlib
import Definitions.hex_2e.hex_c5.Def_ChapterSmCarAlgebra
open BookProof.SmCar



open Finset

variable {n : ℕ}
theorem solution (c : ℂ) (x : FermiFock n) (S : Finset (Fin n)) :
    (c • x) S = c * x S := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
