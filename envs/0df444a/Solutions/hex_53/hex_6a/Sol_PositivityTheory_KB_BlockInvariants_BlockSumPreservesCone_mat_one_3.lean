-- Prove2me | solution 3 for PositivityTheory.KB.BlockInvariants.BlockSumPreservesCone.mat_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:41:48.317679+00:00
-- url     : https://prove2.me/submissions/ccb8cf09-2d54-4b1c-93f7-8dbc3f48c5f7

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_0b.hex_c5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_Transport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open scoped Kronecker ComplexOrder
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
open PositivityTheory.KB.BlockInvariants.BlockSumPreservesCone
variable {L : Type} [Field L] [NumberField L]
omit [NumberField L]
theorem solution (N : ℕ) (w : InfinitePlace L) : mat (one L N).1 w = 1 := by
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
  | (try unfold mat; try unfold one; first | rfl | simp_all | ring | omega | grind | aesop)
