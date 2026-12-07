-- Prove2me | solution 2 for BookProof.BookBrstYangMills.rsmul_eq_csmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:16:01.284262+00:00
-- url     : https://prove2.me/submissions/24412436-affd-4b34-9eb8-5c58f5adf595

-- Generated from ChapterBookBrstYangMills.lean — theorem BookProof.BookBrstYangMills.rsmul_eq_csmul
import Definitions.hex_b9.hex_e9.Def_ChapterBRSTNilpotent
import Definitions.hex_16.hex_12.Def_ChapterQuantumGravityBrstCharge
import Mathlib
import Definitions.hex_2d.hex_ad.Def_ChapterBookBrstYangMills
import Definitions.hex_77.hex_e3.Def_ChapterYangMillsGhostSector
open BookProof.YangMillsGhost
open BookProof.BookBrstYangMills



open MvPolynomial BookProof.BRSTNilpotent BookProof.QuantumGravityBrstCharge

noncomputable section

variable {N : ℕ} (G : GaugeAlgebra N)
theorem solution (r : ℝ) (T : Module.End ℂ (BookState N)) :
    r • T = ((r : ℝ) : ℂ) • T := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
