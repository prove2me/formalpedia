-- Prove2me | solution 1 for BookProof.ChapterA3l.projAsym_idem
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-08T17:04:05.688517+00:00
-- url     : https://prove2.me/submissions/fe211976-4539-41d6-b653-292fcee71001

-- Generated from ChapterA3l.lean — solution of BookProof.ChapterA3l.projAsym_idem
import Mathlib
import Definitions.hex_35.hex_53.Def_ChapterA3l
import Theorems.hex_f3.hex_23.Thm_BookProof_ChapterA3l_swap_sq
open BookProof.ChapterA3l



open Matrix
open scoped Kronecker


open BookProof.ChapterA3 BookProof.ChapterA3j BookProof.ChapterA3k

set_option maxHeartbeats 1000000 in
theorem solution : projAsym * projAsym = projAsym := by

  unfold projAsym
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have key : (1 - BookProof.ChapterA3l.swap) * (1 - BookProof.ChapterA3l.swap) = (2 : ℂ) • (1 - BookProof.ChapterA3l.swap) := by
    rw [sub_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, swap_sq]
    module
  rw [key, smul_smul]
  norm_num
