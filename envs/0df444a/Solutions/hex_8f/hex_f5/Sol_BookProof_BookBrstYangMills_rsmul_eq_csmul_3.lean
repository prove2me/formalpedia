-- Prove2me | solution 3 for BookProof.BookBrstYangMills.rsmul_eq_csmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:07:48.599982+00:00
-- url     : https://prove2.me/submissions/0c66d5be-4d67-4248-8818-fe7a2c50bb8d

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
