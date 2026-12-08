-- Prove2me | solution 3 for BookProof.ChapterIPin.ipin_right
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:35:50.102528+00:00
-- url     : https://prove2.me/submissions/88bf05ac-ba1b-428a-b724-920419f72c0c

-- Generated from ChapterIPin.lean — theorem BookProof.ChapterIPin.ipin_right
import Mathlib
import Definitions.hex_7c.hex_2b.Def_ChapterIPin
open BookProof.ChapterIPin



open Multiplicative

variable {P V : Type*} [Group P] [AddCommGroup V] (Λ : P →* Multiplicative (AddAut V))
theorem solution (Λ : P →* Multiplicative (AddAut V)) (x y : IPin Λ) :
    (x * y).right = x.right * y.right := by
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
  | (try unfold right; try unfold x.right; try unfold y.right; first | rfl | ring | abel | norm_num | simp_all | grind)
