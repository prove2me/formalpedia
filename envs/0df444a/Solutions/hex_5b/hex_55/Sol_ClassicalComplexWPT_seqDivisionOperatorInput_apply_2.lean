-- Prove2me | solution 2 for ClassicalComplexWPT.seqDivisionOperatorInput_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:59:15.181075+00:00
-- url     : https://prove2.me/submissions/e8294294-fd13-4dbc-b77f-f22ccd8e3020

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
    seqDivisionOperatorInput d pf = seqDivisionPerturbation d pf.1 := by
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
  | (try unfold seqDivisionOperatorInput; try unfold seqDivisionPerturbation; first | rfl | simp_all | ring | omega | grind | aesop)
