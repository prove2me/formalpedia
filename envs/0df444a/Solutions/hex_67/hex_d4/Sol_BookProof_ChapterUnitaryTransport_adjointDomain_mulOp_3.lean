-- Prove2me | solution 3 for BookProof.ChapterUnitaryTransport.adjointDomain_mulOp
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:09:44.177246+00:00
-- url     : https://prove2.me/submissions/cc3cd441-e706-47e4-8ce6-ceb3fe5ec96c

-- Generated from ChapterUnitaryTransport.lean — theorem BookProof.ChapterUnitaryTransport.adjointDomain_mulOp
import Mathlib
import Definitions.hex_4e.hex_42.Def_ChapterUnitaryTransport
import Definitions.hex_81.hex_5d.Def_ChapterContinuityUnitaryInfinite
import Definitions.hex_b1.hex_5d.Def_ChapterF7
import Definitions.hex_91.hex_58.Def_ChapterUnboundedPosition
open BookProof.ChapterContinuityUnitaryInfinite
open BookProof.ChapterF7
open BookProof.ChapterUnboundedPosition
open BookProof.ChapterUnitaryTransport


open scoped InnerProductSpace


variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
theorem solution (f : ℤ → ℝ) :
    adjointDomain (mulDomain f) (mulOp f) = BookProof.ChapterUnboundedPosition.adjointDomain f := by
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
  | (try unfold adjointDomain; try unfold mulDomain; try unfold mulOp; first | rfl | omega | ring | norm_num | simp_all | grind)
