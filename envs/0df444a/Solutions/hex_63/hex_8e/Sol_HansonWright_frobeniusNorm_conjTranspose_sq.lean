-- Prove2me | solution 1 for HansonWright.frobeniusNorm_conjTranspose_sq
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T14:05:05.529477+00:00
-- url     : https://prove2.me/submissions/e0847e54-6ed1-4154-af96-7d965ceae554

import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Mathlib.Tactic.NormNum

open HansonWright
theorem _root_.solution {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    frobeniusNorm A.conjTranspose ^ 2 = frobeniusNorm A ^ 2 := by
  have h : HansonWright.frobeniusNormSq A.conjTranspose = HansonWright.frobeniusNormSq A := by
    simp only [HansonWright.frobeniusNormSq, Matrix.conjTranspose_apply, star_trivial]
    exact Finset.sum_comm
  simp only [HansonWright.frobeniusNorm, h]

