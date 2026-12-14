-- Prove2me | solution 2 for HollandLeinhardt.card_isoClass_two
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:22:25.090642+00:00
-- url     : https://prove2.me/submissions/8b6805fc-ec9b-4036-a37f-62d83be9184e

import Mathlib
import Definitions.hex_cd.hex_9a.Def_HL_Census

open Finset MeasureTheory ProbabilityTheory
open HollandLeinhardt
theorem solution : Fintype.card (IsoClass 2) = 3 := by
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
  | (try unfold Fintype.card; try unfold IsoClass; first | rfl | omega | ring | norm_num | simp_all | grind)
