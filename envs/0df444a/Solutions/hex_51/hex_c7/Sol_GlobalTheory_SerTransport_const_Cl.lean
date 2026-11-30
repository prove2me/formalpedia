-- Prove2me | solution 1 for GlobalTheory.SerTransport.const_Cl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T10:12:44.991084+00:00
-- url     : https://prove2.me/submissions/8c260eb7-b5aa-4df6-88ae-7348662ea9de

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_d5.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorSeriesInParameterRescaleOfAlgebraic
import Theorems.hex_a5.hex_68.Thm_GlobalTheory_SerTransport_const_l

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators
open GlobalTheory GlobalTheory.SerTransport
open PowerSeries
variable {p : ℕ} [Fact p.Prime]
variable (g : GL3Theta.G1 p)
namespace GlobalTheory.SerTransport
theorem _root_.solution (c : ℂ_[p]) : constantCoeff (C c * g.l) = 0 := by
  rw [map_mul, const_l, mul_zero]
end GlobalTheory.SerTransport
