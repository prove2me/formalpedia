-- Prove2me | solution 1 for BookProof.ChapterA.IsRReal.cxSystem_isCReal
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-11-06T15:11:51.200447+00:00
-- url     : https://prove2.me/submissions/e3585944-9633-4b10-a7a2-32091c9e7fe8
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

-- Generated from ChapterA1c.lean — solution of BookProof.ChapterA.IsRReal.cxSystem_isCReal
import Mathlib
import Definitions.hex_82.hex_d7.Def_ChapterA1c
import Theorems.hex_7c.hex_3f.Thm_BookProof_ChapterA_cxSystem_isCReal
import Definitions.hex_79.hex_42.Def_ChapterA
import Definitions.hex_99.hex_bf.Def_Complexification
open BookProof.ChapterA



open scoped ComplexConjugate InnerProductSpace RealInnerProductSpace
-- `cxSystem` is declared in `Definitions.Def_Complexification`, under
-- `BookProof.Complexification` — not under `BookProof.ChapterA`.  Verified
-- 2026-11-06 by compiling the PUBLISHED text of that bundle: it does declare
-- the name, so importing + opening it is the whole requirement.
open BookProof.Complexification

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]

set_option maxHeartbeats 1000000 in
theorem solution {M : System ℝ W} (_ : IsRReal M) :
    IsCReal (cxSystem M) := _root_.BookProof.ChapterA.cxSystem_isCReal M
