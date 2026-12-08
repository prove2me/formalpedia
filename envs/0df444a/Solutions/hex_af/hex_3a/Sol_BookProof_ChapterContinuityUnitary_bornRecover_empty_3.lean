-- Prove2me | solution 3 for BookProof.ChapterContinuityUnitary.bornRecover_empty
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:49:02.447124+00:00
-- url     : https://prove2.me/submissions/510dc1b2-d414-4691-b711-439b1f27b96d

-- Generated from ChapterContinuityUnitary.lean — theorem BookProof.ChapterContinuityUnitary.bornRecover_empty
import Mathlib
import Definitions.hex_f3.hex_65.Def_ChapterContinuityUnitary
open BookProof.ChapterContinuityUnitary

variable {N : ℕ} [NeZero N]


open scoped BigOperators Matrix TensorProduct
theorem solution (v : ZMod N → ℝ) (t : ℝ) (psi : ZMod N → ℂ) :
    bornRecover v t psi ∅ = 0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold bornRecover; try unfold psi; first | rfl | simp_all | ring | omega | grind | aesop)
