-- Prove2me | solution 1 for GlobalTheory.MomOne.SmallTranslate.intLt_C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:08:39.975051+00:00
-- url     : https://prove2.me/submissions/2834b24c-61e5-4227-b1c2-b562ef356c6e

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_e5.hex_81.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DvdAevalSubAevalTwo
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Definitions.hex_1e.hex_99.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MultiplicativeShiftEqTranslateBySmallPoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
noncomputable section
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.SmallTranslate
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomOne.SmallTranslate
theorem _root_.solution {n : ℕ} {c : ℂ_[q]} (hc : ‖c‖ ≤ 1) : IntLt n (C c : ℂ_[q]⟦X⟧) := by
  intro m _
  rw [coeff_C]; split_ifs
  · exact hc
  · simp
end GlobalTheory.MomOne.SmallTranslate
