-- Prove2me | solution 2 for ClassicalComplexWPT.seqDivisionPerturbationMap_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:58:27.865143+00:00
-- url     : https://prove2.me/submissions/9400a577-62f5-455a-b7c0-6303521593fe

import Definitions.hex_83.hex_80.Def_ClassicalComplexWPT_WeightedSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Analytic.Constructions
import Definitions.hex_3e.hex_17.Def_ClassicalComplexWPT_L1Division
set_option autoImplicit true
open Finset
open scoped ENNReal NNReal Topology
noncomputable section
open ClassicalComplexWPT
theorem solution (d : ℕ) (p : L1Coeff ℕ) :
    seqDivisionPerturbationMap d p = seqDivisionPerturbation d p := by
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
  | (try unfold seqDivisionPerturbationMap; try unfold seqDivisionPerturbation; first | rfl | simp_all | ring | omega | grind | aesop)
