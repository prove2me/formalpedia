-- Prove2me | solution 4 for BookProof.GaugeFixing.addDeg_fst
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:20:20.981103+00:00
-- url     : https://prove2.me/submissions/5d8ce1d1-598a-4db0-b8d5-30075614d1a3

-- Generated from ChapterGaugeFixing.lean — theorem BookProof.GaugeFixing.addDeg_fst
import Mathlib
import Definitions.hex_7d.hex_ed.Def_ChapterGaugeFixing
open BookProof.GaugeFixing
theorem solution (a b : BiDegree) : (addDeg a b).1 = a.1 + b.1 := by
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
  | (try unfold addDeg; first | rfl | simp_all | ring | omega | grind | aesop)
