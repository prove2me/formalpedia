-- Prove2me | solution 1 for BookProof.ChapterScaledDotProduct.rademacherMean_dot_sq_of_unit_entries
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-09T18:11:35.381395+00:00
-- url     : https://prove2.me/submissions/7565eae9-9a15-4ae0-b988-b23c6e924b09

-- Generated from ChapterScaledDotProduct.lean — solution of BookProof.ChapterScaledDotProduct.rademacherMean_dot_sq_of_unit_entries
import Mathlib
import Definitions.hex_2d.hex_5f.Def_ChapterScaledDotProduct
import Theorems.hex_b0.hex_98.Thm_BookProof_ChapterScaledDotProduct_rademacherMean_dot_sq
import Definitions.hex_26.hex_cb.Def_ChapterSoftmaxSharpness
open BookProof.ChapterScaledDotProduct



open scoped BigOperators

noncomputable section


open BookProof.ChapterSoftmaxSharpness

variable {d : ℕ}

variable {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution {k : Fin d → ℝ} (hk : ∀ i, (k i) ^ 2 = 1) :
    rademacherMean (fun x => (dot (signVec x) k) ^ 2) = (d : ℝ) := by

  rw [rademacherMean_dot_sq, Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => hk i]
  simp
