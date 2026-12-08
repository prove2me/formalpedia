-- Prove2me | solution 3 for BookProof.FockDegreesOfFreedom.Gravity.jetCard
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:12:48.748186+00:00
-- url     : https://prove2.me/submissions/1a0bc84e-25f0-4bdd-b68b-c65a4cab6b4f

-- Generated from ChapterFockDegreesOfFreedom.lean — theorem BookProof.FockDegreesOfFreedom.Gravity.jetCard
import Mathlib
import Definitions.hex_2e.hex_6b.Def_ChapterFockDegreesOfFreedom
open BookProof.FockDegreesOfFreedom
open BookProof.FockDegreesOfFreedom.Gravity



open Fintype
theorem solution : Fintype.card Jet = 84 := by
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
  | (try unfold Fintype.card; try unfold Jet; first | rfl | omega | ring | norm_num | simp_all | grind)
