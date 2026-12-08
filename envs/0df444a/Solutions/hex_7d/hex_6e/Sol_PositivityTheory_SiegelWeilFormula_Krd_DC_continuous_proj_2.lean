-- Prove2me | solution 2 for PositivityTheory.SiegelWeilFormula.Krd.DC.continuous_proj
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:22:56.839877+00:00
-- url     : https://prove2.me/submissions/53069b94-80d1-4970-9678-39b4bcbab812

import Mathlib
import Definitions.hex_d1.hex_42.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_DenseCP
import Definitions.hex_b1.hex_c3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_DenseC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Krd PositivityTheory.SiegelWeilFormula.Krd.DC
variable {ι : Type} [Fintype ι] [DecidableEq ι]
theorem solution (J : Matrix ι ι ℂ) (d : ℂ) : Continuous (proj J d) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold proj; first | fun_prop | continuity | measurability | simp_all | aesop)
