-- Prove2me | solution 3 for BookProof.SmCar.sum_apply_fock
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:33:55.783991+00:00
-- url     : https://prove2.me/submissions/8bd00974-b591-43aa-b12f-b3feae0e94d5

-- Generated from ChapterSmCarAlgebra.lean — theorem BookProof.SmCar.sum_apply_fock
import Mathlib
import Definitions.hex_2e.hex_c5.Def_ChapterSmCarAlgebra
open BookProof.SmCar



open Finset

variable {n : ℕ}
theorem solution (f : Fin n → FermiFock n) (S : Finset (Fin n)) :
    (∑ i : Fin n, f i) S = ∑ i : Fin n, (f i) S := by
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
