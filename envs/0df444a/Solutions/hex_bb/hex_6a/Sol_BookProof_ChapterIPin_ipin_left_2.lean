-- Prove2me | solution 2 for BookProof.ChapterIPin.ipin_left
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:51:02.951958+00:00
-- url     : https://prove2.me/submissions/1728cdda-19ad-4b3b-936c-5fa2219b636a

-- Generated from ChapterIPin.lean — theorem BookProof.ChapterIPin.ipin_left
import Mathlib
import Definitions.hex_7c.hex_2b.Def_ChapterIPin
open BookProof.ChapterIPin



open Multiplicative

variable {P V : Type*} [Group P] [AddCommGroup V] (Λ : P →* Multiplicative (AddAut V))
theorem solution (Λ : P →* Multiplicative (AddAut V)) (x y : IPin Λ) :
    toAdd (x * y).left = toAdd x.left + Multiplicative.toAdd (Λ x.right) (toAdd y.left) := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
