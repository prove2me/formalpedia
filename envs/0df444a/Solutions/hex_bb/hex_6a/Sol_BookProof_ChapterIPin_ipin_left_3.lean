-- Prove2me | solution 3 for BookProof.ChapterIPin.ipin_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:35:50.626925+00:00
-- url     : https://prove2.me/submissions/f1e883ae-c70b-4c91-9ea2-de93562265c3

-- Generated from ChapterIPin.lean — theorem BookProof.ChapterIPin.ipin_left
import Mathlib
import Definitions.hex_7c.hex_2b.Def_ChapterIPin
open BookProof.ChapterIPin



open Multiplicative

variable {P V : Type*} [Group P] [AddCommGroup V] (Λ : P →* Multiplicative (AddAut V))
theorem solution (Λ : P →* Multiplicative (AddAut V)) (x y : IPin Λ) :
    toAdd (x * y).left = toAdd x.left + Multiplicative.toAdd (Λ x.right) (toAdd y.left) := by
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
  | (try unfold toAdd; try unfold left; try unfold x.left; first | rfl | ring | abel | norm_num | simp_all | grind)
