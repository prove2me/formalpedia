-- Prove2me | solution 1 for GlobalTheory.MomOne.TwistMom.zc_natCast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:55:07.714973+00:00
-- url     : https://prove2.me/submissions/ae1a0154-8c0e-4642-9df3-7d93eb11a829

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS
import Definitions.hex_f9.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TwistedMeasureMomentsEqShiftedSeriesJets

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.TwistMom
open GlobalTheory.MomOne.Shift
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomOne.TwistMom
theorem _root_.solution (m : ℕ) : zc (m : ℤ_[q]) = (m : ℂ_[q]) := by simp [zc]
end GlobalTheory.MomOne.TwistMom
