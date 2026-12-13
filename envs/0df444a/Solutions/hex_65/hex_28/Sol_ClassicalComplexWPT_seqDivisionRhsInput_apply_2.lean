-- Prove2me | solution 2 for ClassicalComplexWPT.seqDivisionRhsInput_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:58:24.506707+00:00
-- url     : https://prove2.me/submissions/76716523-b1eb-40d8-a2d5-4bb8d426891d

import Definitions.hex_83.hex_80.Def_ClassicalComplexWPT_WeightedSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Analytic.Constructions
import Definitions.hex_3e.hex_17.Def_ClassicalComplexWPT_L1Division
set_option autoImplicit true
open Finset
open scoped ENNReal NNReal Topology
noncomputable section
open ClassicalComplexWPT
theorem solution (d : ℕ) (pf : L1Coeff ℕ × L1Coeff ℕ) :
    seqDivisionRhsInput d pf = seqHighShift d pf.2 := by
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
  | (try unfold seqDivisionRhsInput; try unfold seqHighShift; first | rfl | simp_all | ring | omega | grind | aesop)
