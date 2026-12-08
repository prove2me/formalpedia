-- Prove2me | solution 3 for QEC.Coding.ProbabilisticConstruction.Resampling.witnessPartition_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:20:19.343921+00:00
-- url     : https://prove2.me/submissions/4e56a767-2f34-458b-9575-0ec25979542e

import Definitions.hex_60.hex_0c.Def_QEC_Coding_ProbabilisticConstruction_LocalLemma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Definitions.hex_45.hex_e8.Def_QEC_Coding_ProbabilisticConstruction_Resampling_WitnessTrees
set_option autoImplicit false
open QEC QEC.Coding QEC.Coding.ProbabilisticConstruction QEC.Coding.ProbabilisticConstruction.Resampling
open scoped BigOperators
universe u
variable {I : Type u} [Fintype I] [DecidableEq I]
variable (G : SimpleGraph I) [DecidableRel G.Adj]
theorem solution (p : I → ℝ) (i : I) :
    witnessPartition G p 0 i = 0 := by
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
  | (try unfold witnessPartition; first | rfl | simp_all | ring | omega | grind | aesop)
