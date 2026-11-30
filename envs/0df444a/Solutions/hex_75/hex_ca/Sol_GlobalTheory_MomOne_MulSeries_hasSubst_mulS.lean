-- Prove2me | solution 1 for GlobalTheory.MomOne.MulSeries.hasSubst_mulS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:46:28.446063+00:00
-- url     : https://prove2.me/submissions/525bb132-24b0-4c9e-8745-7326fd8d5b16

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_46.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpBinomialPowerSubOneSeriesIntegralityCompositio
import Theorems.hex_b5.hex_12.Thm_GlobalTheory_MomOne_MulSeries_constantCoeff_mulS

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
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.MulSeries
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomOne.MulSeries
theorem _root_.solution (a : ℤ_[q]) : HasSubst (mulS a : ℂ_[q]⟦X⟧) :=
  HasSubst.of_constantCoeff_zero' (constantCoeff_mulS a)
end GlobalTheory.MomOne.MulSeries
