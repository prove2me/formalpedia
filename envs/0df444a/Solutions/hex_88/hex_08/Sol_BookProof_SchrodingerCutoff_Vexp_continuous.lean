-- Prove2me | solution 1 for BookProof.SchrodingerCutoff.Vexp_continuous
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:25:37.905489+00:00
-- url     : https://prove2.me/submissions/c5bfceb9-6572-483f-b517-c02525d33ccf

-- Generated from ChapterSchrodingerCutoffEsa.lean — theorem BookProof.SchrodingerCutoff.Vexp_continuous
import Mathlib
import Definitions.hex_cf.hex_01.Def_ChapterSchrodingerCutoffEsa
open BookProof.SchrodingerCutoff



open MeasureTheory Filter Complex
theorem solution : Continuous Vexp := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold Vexp; first | fun_prop | continuity | measurability | simp_all | aesop)
