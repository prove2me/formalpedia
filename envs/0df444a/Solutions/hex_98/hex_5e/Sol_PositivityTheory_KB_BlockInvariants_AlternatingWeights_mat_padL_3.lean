-- Prove2me | solution 3 for PositivityTheory.KB.BlockInvariants.AlternatingWeights.mat_padL
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:37:21.479482+00:00
-- url     : https://prove2.me/submissions/24db915e-dec5-4cf9-80f0-4c1bb54886f5

import Definitions.hex_e5.hex_86.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PStab
import Definitions.hex_22.hex_a9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_Weights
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
open scoped Kronecker
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
open PositivityTheory.KB.BlockInvariants.AlternatingWeights
variable {L : Type} [Field L] [NumberField L]
theorem solution (n M : ℕ) (h : HS L n) (w : InfinitePlace L) : mat (padL n M h) w = padM (mat h w) := by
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
  | (try unfold mat; try unfold padL; try unfold padM; first | rfl | omega | ring | norm_num | simp_all | grind)
