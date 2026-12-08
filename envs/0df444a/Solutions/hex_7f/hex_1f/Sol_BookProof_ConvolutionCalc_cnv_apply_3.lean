-- Prove2me | solution 3 for BookProof.ConvolutionCalc.cnv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:46:05.894858+00:00
-- url     : https://prove2.me/submissions/f066be61-7fa2-4053-832a-cb3648d8569c

-- Generated from ChapterConvolutionCalc.lean — theorem BookProof.ConvolutionCalc.cnv_apply
import Definitions.hex_ee.hex_5f.Def_ChapterQgOneParticleCcEsa
import Definitions.hex_7a.hex_62.Def_ChapterDegSchrodingerCore
import Mathlib
import Definitions.hex_14.hex_e3.Def_ChapterConvolutionCalc
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
open BookProof.HermiteProductCore
open BookProof.ConvolutionCalc



open MeasureTheory
open BookProof.HermiteProductCore BookProof.QgOneParticleCc BookProof.DegSchrodinger

noncomputable section

variable {d : ℕ}
theorem solution (u ρ : Vd d → ℂ) (x : Vd d) : cnv u ρ x = ∫ y, u y * ρ (x - y) := by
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
  | (try unfold cnv; first | rfl | simp_all | ring | omega | grind | aesop)
