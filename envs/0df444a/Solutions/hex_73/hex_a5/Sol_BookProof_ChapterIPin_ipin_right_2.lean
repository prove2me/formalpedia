-- Prove2me | solution 2 for BookProof.ChapterIPin.ipin_right
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:11:06.539461+00:00
-- url     : https://prove2.me/submissions/ab16d024-6290-4ad5-9b7c-8d9701a374b5

-- Generated from ChapterIPin.lean — theorem BookProof.ChapterIPin.ipin_right
import Mathlib
import Definitions.hex_7c.hex_2b.Def_ChapterIPin
open BookProof.ChapterIPin



open Multiplicative

variable {P V : Type*} [Group P] [AddCommGroup V] (Λ : P →* Multiplicative (AddAut V))
theorem solution (Λ : P →* Multiplicative (AddAut V)) (x y : IPin Λ) :
    (x * y).right = x.right * y.right := by 
  first | rfl | exact map_zero _ | exact map_one _ | exact map_add _ _ _ | exact map_sub _ _ _ | exact map_neg _ _ | exact map_mul _ _ _ | exact map_smul _ _ _ | (ext; simp) | simp | ring | omega
