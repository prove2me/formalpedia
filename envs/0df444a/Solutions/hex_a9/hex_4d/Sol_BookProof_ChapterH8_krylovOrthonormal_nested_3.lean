-- Prove2me | solution 3 for BookProof.ChapterH8.krylovOrthonormal_nested
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:10:56.868947+00:00
-- url     : https://prove2.me/submissions/228318e6-fe7d-4135-a041-6e402162fa72

-- Generated from ChapterH8Bases.lean — theorem BookProof.ChapterH8.krylovOrthonormal_nested
import Definitions.hex_99.hex_7d.Def_ChapterH4
import Definitions.hex_f7.hex_12.Def_ChapterH5
import Definitions.hex_48.hex_aa.Def_ChapterH6
import Mathlib
import Definitions.hex_a6.hex_c0.Def_ChapterH8Bases
import Definitions.hex_70.hex_ed.Def_ChapterH8
import Definitions.hex_7c.hex_89.Def_ChapterShiftedQuadraticEsa
open BookProof.ChapterH8


noncomputable section


open BookProof.ChapterH4 BookProof.ChapterH5 BookProof.ChapterH6



variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open ContinuousLinearMap
theorem solution {H : E →ₗ[ℂ] E} {v : E} {m n : ℕ} (hmn : m ≤ n)
    (i : Fin m) :
    krylovOrthonormalSeq H v (i : ℕ)
      = krylovOrthonormalSeq H v ((Fin.castLE hmn i : Fin n) : ℕ) := by
  try intros
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | gcongr
  | (simp_all; first | omega | linarith | nlinarith | positivity | gcongr | norm_num)
  | grind
  | aesop
