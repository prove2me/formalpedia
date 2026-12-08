-- Prove2me | solution 3 for BookProof.ChapterSirkMultiShift.multiShiftSeq_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:57:36.193959+00:00
-- url     : https://prove2.me/submissions/cc7cbd26-e407-4c7e-a370-2bfbe1c34f8f

-- Generated from ChapterSirkMultiShift.lean — theorem BookProof.ChapterSirkMultiShift.multiShiftSeq_succ
import Mathlib
import Definitions.hex_b6.hex_f7.Def_ChapterSirkMultiShift
open BookProof.ChapterSirkMultiShift










noncomputable section


open BookProof.ChapterH5

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E]





variable {H : E →ₗ[K] E} {v : E}
theorem solution (H : E →ₗ[K] E) (z : ℕ → K) (v : E) (k : ℕ) :
    multiShiftSeq H z v (k + 1) = H (multiShiftSeq H z v k) - z k • multiShiftSeq H z v k := by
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
  | (try unfold multiShiftSeq; first | rfl | omega | ring | norm_num | simp_all | grind)
