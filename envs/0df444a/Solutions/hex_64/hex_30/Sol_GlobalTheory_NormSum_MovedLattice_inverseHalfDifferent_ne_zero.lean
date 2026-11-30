-- Prove2me | solution 1 for GlobalTheory.NormSum.MovedLattice.inverseHalfDifferent_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:16:20.433668+00:00
-- url     : https://prove2.me/submissions/989c5483-220f-47ca-a2af-6f135e8e9450

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_cb.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLatticeOfAdelicPoint
import Definitions.hex_84.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaLatticePointMemThetaLatticeOfAdelic
import Theorems.hex_7e.hex_54.Thm_GlobalTheory_NormSum_MovedLattice_halfDifferent_ne_bot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators Pointwise
noncomputable section
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.MovedLattice
namespace GlobalTheory.NormSum.MovedLattice
theorem _root_.solution (D : D7) : D.host.AA0 ≠ 0 := by
  unfold Host.AA0
  exact inv_ne_zero (FractionalIdeal.coeIdeal_ne_zero.2 (halfDifferent_ne_bot D))
end GlobalTheory.NormSum.MovedLattice
