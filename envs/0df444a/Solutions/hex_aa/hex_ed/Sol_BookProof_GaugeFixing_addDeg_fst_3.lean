-- Prove2me | solution 3 for BookProof.GaugeFixing.addDeg_fst
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:52:25.689744+00:00
-- url     : https://prove2.me/submissions/8046d564-5cf5-425a-8a79-00217cab7bd5

-- Generated from ChapterGaugeFixing.lean — theorem BookProof.GaugeFixing.addDeg_fst
import Mathlib
import Definitions.hex_7d.hex_ed.Def_ChapterGaugeFixing
open BookProof.GaugeFixing
theorem solution (a b : BiDegree) : (addDeg a b).1 = a.1 + b.1 := by 
  rfl
