-- Prove2me | solution 2 for BookProof.ChapterH8.krylovOrthonormal_nested
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:48:42.159404+00:00
-- url     : https://prove2.me/submissions/abab56a1-5518-40e9-bca8-72c0481ce709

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
